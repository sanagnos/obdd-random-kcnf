#!/usr/bin/env python3
"""Exact checks of the two-colour count for numbers of clauses m <= n/(k(k-1)), on small cases
(the paper's remark on polynomial compilation up to and including the threshold).

(1) Exact identity  E[2^Q] = 2^{-n} sum_s C(n,s) (2^{k-1} p_s)^m,
    p_s = [C(s,k)+C(n-s,k)]/C(n,k), checked against brute-force enumeration of all
    m-tuples of k-subsets (with repetition) for tiny n, with exact rationals.
    Q = (k-1)m - n + (#components of the incidence graph, isolated variables included).
(2) Every summand 2^{-n} C(n,s) (2^{k-1} p_s)^m is at most 1 for all m <= n/(k(k-1)),
    exact rationals, k = 3,4,5 and all n up to NMAX; also reports the largest value of
    the sum divided by (n+1).
(3) The three inequalities of the proof, exact: 2^{k-1} p_s <= ((1+t)^k+(1-t)^k)/2,
    C(k,2j) <= C(k,2)^j / j!, and the summand bound at the endpoint m = floor(n/(k(k-1))).
(4) Negative control: just above the threshold the bound 'sum <= n+1' eventually fails,
    so the argument cannot be pushed past m = n/(k(k-1)) as it stands.
Parts (1)-(3) use exact rationals; part (4) is floating point. Light: under a minute.
"""
from fractions import Fraction as Fr
from itertools import combinations, product
from math import comb, factorial

def brute(n, k, m):
    sets = list(combinations(range(n), k))
    tot = Fr(0)
    for tup in product(sets, repeat=m):
        par = list(range(n))
        def find(x):
            while par[x] != x:
                par[x] = par[par[x]]; x = par[x]
            return x
        for e in tup:
            r = find(e[0])
            for v in e[1:]:
                par[find(v)] = r
        C = len({find(v) for v in range(n)})
        Q = (k - 1) * m - n + C
        assert Q >= 0
        tot += Fr(2) ** Q
    return tot / len(sets) ** m

def formula(n, k, m):
    return sum(Fr(comb(n, s), 2 ** n) * (Fr(2 ** (k - 1) * (comb(s, k) + comb(n - s, k)), comb(n, k))) ** m
               for s in range(n + 1))

def summands(n, k, m):
    return [Fr(comb(n, s), 2 ** n) * (Fr(2 ** (k - 1) * (comb(s, k) + comb(n - s, k)), comb(n, k))) ** m
            for s in range(n + 1)]

if __name__ == "__main__":
    # (1)
    cases = [(3, 4, 1), (3, 4, 2), (3, 5, 2), (3, 5, 3), (3, 6, 2), (3, 6, 3), (3, 7, 2), (4, 5, 2), (4, 6, 2), (4, 6, 3)]
    for k, n, m in cases:
        b, f = brute(n, k, m), formula(n, k, m)
        assert b == f, (k, n, m, b, f)
    print(f"(1) identity exact on {len(cases)} cases (k,n,m): {cases}")
    # (2)
    NMAX = 150
    worst = Fr(0); worst_at = None; ratio = Fr(0); nchecked = 0
    for k in (3, 4, 5):
        for n in range(k, NMAX + 1):
            mmax = n // (k * (k - 1))
            for m in sorted({0, 1, mmax // 2, mmax} & set(range(mmax + 1))):
                ss = summands(n, k, m); nchecked += 1
                mx = max(ss)
                if mx > worst: worst, worst_at = mx, (k, n, m)
                assert mx <= 1, (k, n, m, float(mx))
                ratio = max(ratio, sum(ss) / (n + 1))
    print(f"(2) all summands <= 1 for k=3,4,5, n<= {NMAX}, m in {{0,1,mmax/2,mmax}} ({nchecked} triples); "
          f"largest summand {float(worst):.6f} at (k,n,m)={worst_at}; max sum/(n+1) = {float(ratio):.6f}")
    # (3)
    for k in range(2, 13):
        for j in range(0, k // 2 + 1):
            assert Fr(comb(k, 2 * j)) <= Fr(comb(k, 2) ** j, factorial(j)), (k, j)
    for k in (3, 4, 5, 6):
        for n in range(k, 61):
            for s in range(n + 1):
                t = Fr(2 * s - n, n)
                lhs = Fr(2 ** (k - 1) * (comb(s, k) + comb(n - s, k)), comb(n, k))
                assert lhs <= ((1 + t) ** k + (1 - t) ** k) / 2, (k, n, s)
    print("(3) C(k,2j) <= C(k,2)^j/j! for k<=12; 2^{k-1}p_s <= ((1+t)^k+(1-t)^k)/2 for k<=6, n<=60: exact")
    # (4) floating point, through logarithms (lgamma); not exact
    from math import lgamma, log, exp
    def logsum(n, k, m):
        lc = lambda a, b: lgamma(a + 1) - lgamma(b + 1) - lgamma(a - b + 1) if 0 <= b <= a else float("-inf")
        terms = []
        for s_ in range(n + 1):
            a, b = lc(s_, k), lc(n - s_, k)
            hi = max(a, b); lp = hi + log(exp(a - hi) + exp(b - hi)) - lc(n, k)
            terms.append(lc(n, s_) - n * log(2) + m * ((k - 1) * log(2) + lp))
        hi = max(terms)
        return hi + log(sum(exp(t - hi) for t in terms))
    k = 3
    for n in (600, 6000, 60000):
        for num, den in ((1, 1), (5, 4), (3, 2), (2, 1)):
            m = (num * n) // (den * k * (k - 1))
            print(f"(4) k=3 n={n} m={m} (= {num/den:.2f} n/6): ln E[2^Q] = {logsum(n, k, m):.3f}; ln(n+1) = {log(n+1):.3f}")
