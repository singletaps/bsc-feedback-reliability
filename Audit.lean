module

import BscFeedbackReliability
import Lean.Util.CollectAxioms

/-!
# Standalone tests and axiom audit

Run `lake env lean Audit.lean`. This file is outside the library import graph.
The original handoff selection comes first. The final check covers all imported
project module entries, including compiler-generated declarations.
-/

namespace BscFeedbackReliability

/-- There is no message error with just one possible message. -/
example (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    minAvgErrorProb p n 1 = 0 := by
  refine le_antisymm ?_ (minAvgErrorProb_nonneg hp0 hp1)
  let enc : FeedbackEncoder 1 n := fun _ _ _ => false
  let dec : Decoder 1 n := fun _ => 0
  apply le_trans (minAvgErrorProb_le hp0 hp1 enc dec)
  simp [avgErrorProb, dec]

/-- The first channel use has no causal input from the received block. -/
example {m n : ℕ} (enc : FeedbackEncoder m (n + 1)) (i : Fin m)
    (y z : Fin (n + 1) → Bool) :
    enc 0 i (prefixOf y 0) = enc 0 i (prefixOf z 0) := by
  congr 1
  funext t
  exact Fin.elim0 t

/-- Every positive block length at a positive rate has at least two messages. -/
example {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R) : 2 ≤ msgCount n R := by
  have h : (1 : ℝ) < 2 ^ ((n : ℝ) * R) :=
    Real.one_lt_rpow (by norm_num) (by positivity)
  have h' : (1 : ℝ) < msgCount n R := lt_of_lt_of_le h (Nat.le_ceil _)
  exact_mod_cast h'

/-! ## Original handoff -/

#print axioms exact_bsc_feedback_reliability
#print axioms exact_bsc_feedback_reliability_piecewise
#print axioms bsc_feedback_converse
#print axioms bsc_feedback_achievability
#print axioms bsc_feedback_finite_achievability
#print axioms three_msg_lower_bound
#print axioms burnashev_n2_counterexample

/-! ## Additional results and model checks -/

#print axioms bsc_feedback_liminf
#print axioms bsc_feedback_operational
#print axioms minAvgErrorProb_attained
#print axioms minAvgErrorProb_pos
#print axioms sum_bscProb_eq_one
#print axioms h2InvLeft_mem
#print axioms existsUnique_aStar
#print axioms existsUnique_RParam_eq
#print axioms bsc_transition
#print axioms tangentBound_eq_piecewise
#print axioms tangentBound_eq_dual
#print axioms exists_dual_attaining_tangentBound
#print axioms three_msg_greedy_optimal
#print axioms threeMsgConst_pos
#print axioms triplet_converse_bound
#print axioms hybridPot_step_exp_avg
#print axioms minAvgErrorProb_three_eq
#print axioms minAvgErrorProb_n2
#print axioms burnashev_n2_rhs

end BscFeedbackReliability

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut names := ({} : NameSet)
  let mut mods : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`BscFeedbackReliability).isPrefixOf mod then
      mods := mods + 1
      for name in data.constNames do
        let deps ← collectAxioms name
        for dep in deps do
          unless allowed.contains dep do throwError m!"Unexpected dependency {dep} in {name}"
        names := names.insert name
  if names.isEmpty then throwError "No local declarations found"
  logInfo m!"PASS  {mods} modules, {names.toList.length} declarations within the allowlist"
