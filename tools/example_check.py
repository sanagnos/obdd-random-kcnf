"""Brute-force check of the worked example of main.tex: the short version at the
start of Section 3 and the full walkthrough in Appendix B.

Every number the example quotes is computed here exactly, by enumeration, and asserted;
the script prints them and ends with RESULT: PASS. A literal (v, s) is satisfied by an
assignment a when a[v] == s (the convention of Section 2).

The example: variables x1..x11 in the order x1 < x2 < ... < x11; the line
    S = {C1, D1, D2, C2},  C1 = x1 v ~x2 v x4,  D1 = ~x4 v x5 v x8,
                           D2 = x5 v ~x7 v x9,  C2 = ~x3 v x6 v ~x7;
the cut L = {x1, x2, x3}; separation D0 = 2R+1 = 3 (R = 1); and the frozen line
S+ = S u Z, where Z is the four clauses x4 v (+-x10) v (+-x11), which force x4 = 1.

Checked:
  1. G(S) distances; the clauses crossing L and the cut {x1..x5}; the largest 3-separated
     crossing set at each cut; nu(S) (maximum over all 12 cuts).
  2. Lemma 3.2's constants k=3, beta=2, rho=1/2, R=1, t0=1 are admissible; S satisfies (E)
     with beta=2 for every subfamily, and (H): its densest subfamily has density 4/9 <= 1/2.
  3. The residual for the gadgets C1 (a=x1, b=x4) and C2 (a=x3, b=x6); Hall's condition
     on all 15 nonempty subfamilies; a matching; the assignment sigma it gives; and
     (AND S)|sigma == (x1 v x4) & (~x3 v x6) on all 16 inputs.
  4. The 2^2 subfunctions of Lemma 3.1, and cw(AND S, L) over all 2^3 assignments to L.
  5. nu along two conjunction schedules, with theta = 1.
  6. S+: nu at every cut, the density of Z, (E) for S+ (holds at t0 = 1, fails at t0 = 2),
     the residual (Z's four shortened clauses are a Hall violator, and the residual is
     unsatisfiable), and cw(AND S+, .) at every cut (2 at L, 5 at {x1..x5}).
  7. The remaining statements of the text: the shared variables of G(S);
     S is the unique densest subfamily; proper 3-uniformity and the trivial constants; the
     gadgets are legal and x4 is C1's only variable outside L; x8 is the one unmatched
     variable; S+ has the same separated pair at L; Z's shortened clauses are found by the
     same Hall test as for S; S+ violates (H); and Theorem 5.1's calibration (rho > 1/beta
     forces R >= 2 and t0 >= 2; theta >= 1 iff t0 >= (3B+|Bad|)/(rho-1/beta)).
Usage: python3 example_check.py
"""
from fractions import Fraction
from itertools import combinations, product

K, BETA, RHO, R, T0 = 3, 2, Fraction(1, 2), 1, 1
D0 = 2 * R + 1
ORDER = list(range(1, 12))       # x1 < x2 < ... < x11; cut c is the prefix ORDER[:c]
CUT = 3                          # L = {x1, x2, x3}


def cl(*lits):
    """cl(1, -2, 4) is the clause x1 v ~x2 v x4."""
    return frozenset((abs(l), l > 0) for l in lits)


C1, D1, D2, C2 = cl(1, -2, 4), cl(-4, 5, 8), cl(5, -7, 9), cl(-3, 6, -7)
Z = [cl(4, s * 10, t * 11) for s in (1, -1) for t in (1, -1)]
S, SPLUS = [C1, D1, D2, C2], [C1, D1, D2, C2] + Z
NAME = {C1: "C1", D1: "D1", D2: "D2", C2: "C2", **{c: f"Z{i + 1}" for i, c in enumerate(Z)}}
GADGETS = [(C1, 1, 4), (C2, 3, 6)]          # (clause, a_i in L, b_i outside L)


def vs(T):
    return set().union(*({v for v, _ in C} for C in T))


def show(C):
    return " v ".join(("" if s else "~") + f"x{v}" for v, s in sorted(C))


def names(T):
    return [NAME[C] for C in T]


def sat(C, a):
    return any(a.get(v) == s for v, s in C)


def dist(T):
    """All-pairs distances in G(T); unreachable pairs are absent."""
    out = {}
    for C in T:
        d, frontier = {C: 0}, [C]
        while frontier:
            nxt = []
            for X in frontier:
                for Y in T:
                    if Y not in d and vs([X]) & vs([Y]):
                        d[Y] = d[X] + 1
                        nxt.append(Y)
            frontier = nxt
        out.update({(C, Y): dy for Y, dy in d.items()})
    return out


def crossing(T, cut):
    L = set(ORDER[:cut])
    return [C for C in T if vs([C]) & L and vs([C]) - L]


def nu_at(T, cut):
    """Largest pairwise D0-separated set of clauses of T crossing the cut (brute force)."""
    dd, Y = dist(T), crossing(T, cut)
    for r in range(len(Y), 0, -1):
        for Q in combinations(Y, r):
            if all(dd.get((A, B), float("inf")) >= D0 for A, B in combinations(Q, 2)):
                return r, list(Q)
    return 0, []


def nu(T):
    return max(nu_at(T, c)[0] for c in range(len(ORDER) + 1))


def subfunction(T, a, rest):
    """Truth table of (AND T) with the assignment a fixed, over the variables `rest`."""
    return tuple(all(sat(C, {**a, **dict(zip(rest, y))}) for C in T)
                 for y in product((False, True), repeat=len(rest)))


def cw(T, cut):
    L = ORDER[:cut]
    rest = sorted(vs(T) - set(L))
    return len({subfunction(T, dict(zip(L, x)), rest)
                for x in product((False, True), repeat=len(L))})


def max_density(T):
    return max((Fraction(r, len(vs(U))), names(U))
               for r in range(1, len(T) + 1) for U in combinations(T, r))


def residual(T, gadgets):
    """Lemma 3.2's residual family as (index name, clause): shortened clauses, then units."""
    gs, ab = [g for g, _, _ in gadgets], {v for _, a, b in gadgets for v in (a, b)}
    res = [(NAME[C] + "'", frozenset(l for l in C if l[0] not in ab)) for C in T if C not in gs]
    res += [(f"u{NAME[g][1:]}", frozenset({(v, not s)}))
            for g, a, b in gadgets for v, s in sorted(g) if v not in (a, b)]
    return res


def hall_violators(res):
    return [[n for n, _ in U] for r in range(1, len(res) + 1) for U in combinations(res, r)
            if len(vs([c for _, c in U])) < len(U)]


def matching(res):
    """The first injective choice of one variable per clause, in sorted order."""
    for choice in product(*[sorted(v for v, _ in c) for _, c in res]):
        if len(set(choice)) == len(choice):
            return dict(zip([n for n, _ in res], choice))
    return None


def satisfiable(clauses):
    V = sorted(vs(clauses))
    return any(all(sat(c, dict(zip(V, x))) for c in clauses)
               for x in product((False, True), repeat=len(V)))


def main():
    print("order x1 < ... < x11; L = {x1, x2, x3}; D0 = 3")
    print("S:", "; ".join(f"{NAME[C]} = {show(C)}" for C in S))

    # 1. crossings, separation, nu
    dd = dist(S)
    print("distances in G(S):", {f"{NAME[A]}-{NAME[B]}": dd[A, B] for A, B in combinations(S, 2)})
    assert [dd[C1, D1], dd[D1, D2], dd[D2, C2], dd[C1, D2], dd[D1, C2], dd[C1, C2]] == [1, 1, 1, 2, 2, 3]
    assert names(crossing(S, CUT)) == ["C1", "C2"] and names(nu_at(S, CUT)[1]) == ["C1", "C2"]
    assert names(crossing(S, 5)) == ["D1", "D2", "C2"] and nu_at(S, 5)[0] == 1
    per_cut = [nu_at(S, c)[0] for c in range(len(ORDER) + 1)]
    print("crossing L:", names(crossing(S, CUT)), "| crossing {x1..x5}:", names(crossing(S, 5)),
          "| separated crossings per cut:", per_cut)
    assert nu(S) == 2 and per_cut.index(2) == CUT and per_cut.count(2) == 1
    print("nu(S) = 2, attained only at L")

    # 2. Lemma 3.2's hypotheses, literally, at this size
    assert K < 2 * BETA and R >= 1 and R >= Fraction(K - BETA, BETA - 1)
    assert R >= (K * RHO - 1) / (1 - RHO) and T0 >= (K * RHO - 1) / (1 - RHO)
    assert all(len(vs(U)) >= BETA * len(U) for r in range(1, 5) for U in combinations(S, r))
    md = max_density(S)
    assert md == (Fraction(4, 9), ["C1", "D1", "D2", "C2"]) and md[0] <= RHO
    print(f"Lemma 3.2 with k=3, beta=2, rho=1/2, R=1, t0=1: constants admissible, (E) for every "
          f"subfamily, (H): max density {md[0]} (all of S)")

    # 3. residual, Hall, matching, sigma, the NAND restriction
    res = residual(S, GADGETS)
    print("residual:", "; ".join(f"{n} = {show(c)}" for n, c in res))
    assert [(n, show(c)) for n, c in res] == [("D1'", "x5 v x8"), ("D2'", "x5 v ~x7 v x9"),
                                             ("u1", "x2"), ("u2", "x7")]
    assert hall_violators(res) == []
    m = matching(res)
    assert m == {"D1'": 5, "D2'": 9, "u1": 2, "u2": 7}
    sigma = {m[n]: dict(c)[m[n]] for n, c in res}         # each matched variable satisfies its clause
    sigma[8] = False                                       # the one unmatched non-gadget variable
    assert sigma == {5: True, 9: True, 2: True, 7: True, 8: False}
    print("Hall: no violator among 15 subfamilies; matching", {n: f"x{v}" for n, v in m.items()},
          "| sigma:", {f"x{v}": int(b) for v, b in sorted(sigma.items())})
    assert all(all(sat(C, {**sigma, 1: x1, 4: x4, 3: x3, 6: x6}) for C in S)
               == ((x1 or x4) and ((not x3) or x6))
               for x1, x4, x3, x6 in product((False, True), repeat=4))
    print("(AND S)|sigma = (x1 v x4) & (~x3 v x6): checked on all 16 inputs")

    # 4. Lemma 3.1's 2^r subfunctions, and the exact cut width
    rest = sorted(vs(S) - {1, 2, 3})
    subs = {subfunction(S, {1: x1, 2: True, 3: x3}, rest) for x1, x3 in product((False, True), repeat=2)}
    assert len(subs) == 4 and cw(S, CUT) == 4
    print("Lemma 3.1: x2 = 1, (x1, x3) ranging over {0,1}^2 gives 4 distinct subfunctions; "
          "cw(AND S, L) = 4 exactly")

    # 5. the stopping rule, theta = 1
    S1, S2 = [C1, D1], [D2, C2]
    sched_a = [("C1", [C1]), ("D1", [D1]), ("D2", [D2]), ("C2", [C2]),
               ("S1 = {C1, D1}", S1), ("S2 = {D2, C2}", S2), ("S = S1 u S2", S)]
    nus = [nu(T) for _, T in sched_a]
    assert nus == [1, 1, 1, 1, 1, 1, 2]
    print("schedule A:", [(n, v) for (n, _), v in zip(sched_a, nus)], "-> stops at S")
    ZZ = [Z[0], Z[1]], [Z[2], Z[3]]
    sched_b = [(NAME[c], [c]) for c in Z] + [("Z1 & Z2", ZZ[0]), ("Z3 & Z4", ZZ[1]), ("Z", Z),
                                            ("S1", S1), ("S1 u Z", S1 + Z), ("S2", S2),
                                            ("S+ = (S1 u Z) u S2", S1 + Z + S2)]
    nus_b = [nu(T) for _, T in sched_b]
    assert nus_b == [1] * 10 + [2]
    print("schedule B:", [(n, v) for (n, _), v in zip(sched_b, nus_b)], "-> stops at S+")

    # 6. the frozen line S+
    per_cut_plus = [nu_at(SPLUS, c)[0] for c in range(len(ORDER) + 1)]
    assert per_cut_plus == [0, 1, 1, 2, 2, 2, 2, 1, 1, 1, 1, 0]
    ddp = dist(SPLUS)
    assert all(C2 in crossing(SPLUS, c) and any(z in crossing(SPLUS, c) and ddp[z, C2] >= D0 for z in Z)
               for c in (4, 5, 6))                                     # {Zi, C2} attains nu there
    assert all(len(vs([C])) >= BETA for C in SPLUS)                       # (E) at t0 = 1
    assert not all(len(vs(U)) >= BETA * 2 for U in combinations(SPLUS, 2))  # fails at t0 = 2
    assert Fraction(len(Z), len(vs(Z))) == Fraction(4, 3) and max_density(SPLUS)[0] == Fraction(4, 3)
    assert all(not all(sat(c, {4: False, 10: y, 11: z}) for c in Z) for y, z in product((0, 1), repeat=2))
    resp = residual(SPLUS, GADGETS)
    zres = [(n, c) for n, c in resp if n.startswith("Z")]
    assert sorted(show(c) for _, c in zres) == ["x10 v x11", "x10 v ~x11", "~x10 v x11", "~x10 v ~x11"]
    assert len(vs([c for _, c in zres])) == 2 and not satisfiable([c for _, c in resp])
    cw_plus = [cw(SPLUS, c) for c in range(len(ORDER) + 1)]
    assert cw_plus[CUT] == 2 and cw_plus[4] == 3 and cw_plus[5] == 5
    print("S+: separated crossings per cut:", per_cut_plus, "| cw per cut:", cw_plus)
    print("S+ = S u Z: nu = 2 (at L, and at {x1..x4}..{x1..x6} by some Zi and C2), (E) holds at "
          "t0 = 1 but not t0 = 2, Z has density 4/3 and forces x4 = 1; its shortened clauses "
          "are 4 clauses on {x10, x11} (Hall violator), residual unsatisfiable; cw(AND S+, L) = 2 < 2^2")

    # 7. the remaining statements of the text, each asserted
    L = set(ORDER[:CUT])
    assert [vs([A]) & vs([B]) for A, B in [(C1, D1), (D1, D2), (D2, C2)]] == [{4}, {5}, {7}]
    assert len(ORDER) == 11 and len(per_cut) == 12                         # x1..x11, twelve cuts
    dens = sorted((Fraction(r, len(vs(U))) for r in range(1, 5) for U in combinations(S, r)),
                  reverse=True)
    assert dens[0] == Fraction(4, 9) and dens[1] < Fraction(4, 9)          # S is the unique densest
    assert all(len(C) == len(vs([C])) == K for C in SPLUS)                 # proper 3-uniform
    assert BETA > 1 and 0 <= RHO < 1 and D0 == 3
    assert all(a in L & vs([C]) and b in vs([C]) - L for C, a, b in GADGETS)
    assert vs([C1]) - L == {4} and vs([C2]) - L == {6, 7}
    assert dict(res)["D2'"] == D2                                          # D2 is untouched
    assert vs(S) - {a for _, a, _ in GADGETS} - {b for _, _, b in GADGETS} - set(m.values()) == {8}
    assert names(crossing(SPLUS, CUT)) == ["C1", "C2"] and ddp[C1, C2] == 3
    assert names(nu_at(SPLUS, CUT)[1]) == ["C1", "C2"]
    assert sorted(n for n, _ in zres) in hall_violators(resp)              # the same Hall test as for S
    assert max_density(SPLUS)[0] > RHO                                     # S+ violates (H)
    assert cw(S, 4) == 5 and cw(S, 5) == 7                                 # for comparison with cw_plus
    # Theorem 5.1 needs rho > 1/beta = 1/2; then (k rho - 1)/(1 - rho) > 1, so R >= 2 and t0 >= 2
    assert (K * Fraction(1, BETA) - 1) / (1 - Fraction(1, BETA)) == 1
    assert all((K * r - 1) / (1 - r) > 1 for r in (Fraction(i, 1000) for i in range(501, 1000)))
    # theta = ((rho - 1/beta) t0 - |Bad|)/(3B) >= 1  iff  t0 >= (3B + |Bad|)/(rho - 1/beta)
    for rho, beta, t0, bad, B in product((Fraction(3, 5), Fraction(4, 5)), (2, Fraction(7, 4)),
                                         range(0, 200, 7), range(0, 5), range(1, 6)):
        if rho > 1 / Fraction(beta):
            g = rho - 1 / Fraction(beta)
            assert ((g * t0 - bad) / (3 * B) >= 1) == (t0 >= (3 * B + bad) / g)
    print("remaining statements: shared variables {x4}, {x5}, {x7}; S unique densest; proper "
          "3-uniform; gadgets legal, b1 = x4 only; x8 unmatched; S+ separated pair at L; Z's "
          "Hall violator; S+ violates (H); Theorem 5.1 forces R >= 2, t0 >= 2; theta >= 1 iff "
          "t0 >= (3B+|Bad|)/(rho-1/beta)")
    print("RESULT: PASS")


if __name__ == "__main__":
    main()
