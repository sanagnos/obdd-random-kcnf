/-
Copyright (c) 2026 Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stelios Anagnostopoulos
-/
import ObddLB.Random.Semantic
import ObddLB.Random.Signs
import ObddLB.Random.LabelFree

/-!
# The solution module for `comparator.json`

It only imports the modules of `ObddLB` that prove the four theorems stated in
`Challenge.lean`, under the same names:

* `ObddLB.random_kcnf_obdd_size_semantic` (`ObddLB/Random/Semantic.lean`);
* `ObddLB.random_kcnf_obddr_size_semantic` (`ObddLB/Random/Semantic.lean`);
* `ObddLB.random_kcnf_obdd_size_allsigns` (`ObddLB/Random/Signs.lean`);
* `ObddLB.random_kcnf_labelfree_above_allsigns` (`ObddLB/Random/LabelFree.lean`).

This module must never be imported together with `Challenge`: the two define the same names.
-/
