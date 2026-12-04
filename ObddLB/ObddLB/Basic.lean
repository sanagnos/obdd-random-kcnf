/-
Copyright (c) 2026 Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stelios Anagnostopoulos
-/
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.Pi

/-!
# Basic definitions: literals, clauses, CNF satisfaction, cuts, the clause graph

Shared by every file of the order-free OBDD(∧) lower-bound development.
-/

open Finset

namespace ObddLB

/-- A literal: a variable together with the Boolean value that satisfies it. -/
abbrev Lit (α : Type*) := α × Bool

/-- A clause: a finite set of literals. -/
abbrev Clause (α : Type*) := Finset (Lit α)

variable {α : Type*} [DecidableEq α]

/-- The variables of a clause. -/
def Clause.vars (C : Clause α) : Finset α := C.image Prod.fst

/-- A clause is proper if no variable occurs in two of its literals. -/
def Clause.Proper (C : Clause α) : Prop :=
  ∀ l ∈ C, ∀ l' ∈ C, l.1 = l'.1 → l = l'

/-- The assignment `σ` satisfies the clause `C`. -/
def Clause.Sat (σ : α → Bool) (C : Clause α) : Prop := ∃ l ∈ C, σ l.1 = l.2

/-- The variables of a family of clauses. -/
def varsOf (S : Finset (Clause α)) : Finset α := S.biUnion Clause.vars

/-- The assignment `σ` satisfies every clause of `S`. -/
def CNFSat (σ : α → Bool) (S : Finset (Clause α)) : Prop := ∀ C ∈ S, C.Sat σ

/-- A clause crosses the cut `L` (a set of variables, the prefix of an order)
if it has a variable in `L` and a variable outside `L`. -/
def Crosses (L : α → Prop) (C : Clause α) : Prop :=
  (∃ v ∈ C.vars, L v) ∧ ∃ v ∈ C.vars, ¬ L v

/-- The clause-intersection graph on all clauses: distinct clauses sharing a variable. -/
def clauseGraph (α : Type*) [DecidableEq α] : SimpleGraph (Clause α) where
  Adj C D := C ≠ D ∧ (C.vars ∩ D.vars).Nonempty
  symm := ⟨fun C D h => ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun C h => h.1 rfl⟩

/-- The clause graph of a family `S`: the induced subgraph on `S`. -/
abbrev graphOf (S : Finset (Clause α)) : SimpleGraph (S : Set (Clause α)) :=
  (clauseGraph α).induce (S : Set (Clause α))

end ObddLB
