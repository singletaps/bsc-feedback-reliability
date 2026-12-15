module

import BscFeedbackReliability

/-!
# Original interface regression tests

Each example applies a public result to the arguments of the original handoff.
Extra reflexivity tests compare definitions containing proof terms that Lean named
differently after the module migration. This file runs separately from the library.
-/

open scoped BigOperators

namespace BscFeedbackReliability

-- Achievability.lean

-- minAvgErrorProb_pos
example {m n : ℕ} (hm : 2 ≤ m) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    0 < minAvgErrorProb p n m :=
  @BscFeedbackReliability.minAvgErrorProb_pos m n hm p hp0 hp1

-- mismatchCount_snoc
example {m k : ℕ} (enc : FeedbackEncoder m k)
    (lastBit : (Fin k → Bool) → Fin m → Bool) (i : Fin m)
    (y₀ : Fin k → Bool) (b : Bool) :
    mismatchCount (snocEnc enc lastBit) i (Fin.snoc y₀ b) =
      mismatchCount enc i y₀ + (if lastBit y₀ i ≠ b then 1 else 0) :=
  @BscFeedbackReliability.mismatchCount_snoc m k enc lastBit i y₀ b

-- scoreOf_snoc_true
example {m k : ℕ} (enc : FeedbackEncoder m k)
    (lastBit : (Fin k → Bool) → Fin m → Bool) (y₀ : Fin k → Bool) (i : Fin m) :
    scoreOf (snocEnc enc lastBit) (Fin.snoc y₀ true) i =
      scoreOf enc y₀ i + (if lastBit y₀ i then (1 : ℝ) else -1) :=
  @BscFeedbackReliability.scoreOf_snoc_true m k enc lastBit y₀ i

-- scoreOf_snoc_false
example {m k : ℕ} (enc : FeedbackEncoder m k)
    (lastBit : (Fin k → Bool) → Fin m → Bool) (y₀ : Fin k → Bool) (i : Fin m) :
    scoreOf (snocEnc enc lastBit) (Fin.snoc y₀ false) i =
      scoreOf enc y₀ i - (if lastBit y₀ i then (1 : ℝ) else -1) :=
  @BscFeedbackReliability.scoreOf_snoc_false m k enc lastBit y₀ i

-- hybridStepRule_spec
example {m : ℕ} (hm : 2 ≤ m) {lam κ A η : ℝ}
    (hlam : 0 < lam) (hκ_ge : lam ≤ κ) (hA : 0 < A) (hη0 : 0 < η) (hη1 : η < 1 / 3)
    (x : Fin m → ℝ) :
    let K_lam := Real.exp lam * Real.sinh lam / lam
    let eps := 2 / (A * η) + K_lam * η
    let s_b := hybridStepRule hm hlam hκ_ge hA hη0 hη1 x
    let s : Fin m → ℝ := fun i => if s_b i then 1 else -1
    (Real.exp (κ * hybridPot hm lam A (fun i => x i + s i)) +
     Real.exp (κ * hybridPot hm lam A (fun i => x i - s i))) / 2 ≤
    Real.exp (κ * hybridPot hm lam A x + κ * eps) *
      max (Real.cosh (κ / 3)) ((Real.cosh lam) ^ (κ / lam)) :=
  @BscFeedbackReliability.hybridStepRule_spec m hm lam κ A η hlam hκ_ge hA hη0 hη1 x

-- hybridEnc_exp_avg_bound
example {m : ℕ} (hm : 2 ≤ m) {lam κ A η : ℝ}
    (hlam : 0 < lam) (hκ_ge : lam ≤ κ) (hA : 0 < A) (hη0 : 0 < η) (hη1 : η < 1 / 3)
    (n : ℕ) :
    let K_lam := Real.exp lam * Real.sinh lam / lam
    let eps := 2 / (A * η) + K_lam * η
    let M := max (Real.cosh (κ / 3)) ((Real.cosh lam) ^ (κ / lam))
    (1 / (2 : ℝ) ^ n) *
      ∑ y : Fin n → Bool,
        Real.exp (κ * hybridPot hm lam A (scoreOf (hybridEnc hm hlam hκ_ge hA hη0 hη1 n) y)) ≤
      Real.exp (κ * hybridPot hm lam A (fun _ => 0) + (n : ℝ) * κ * eps) * M ^ n :=
  @BscFeedbackReliability.hybridEnc_exp_avg_bound m hm lam κ A η hlam hκ_ge hA hη0 hη1 n

-- bsc_feedback_finite_achievability
example {m n : ℕ} (hm : 2 ≤ m) {p a A η : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1 / 2) (ha : 1 ≤ a) (hA : 0 < A) (hη0 : 0 < η) (hη1 : η < 1 / 3) :
    let κ := kappa p
    let lam := κ / a
    let K_lam := Real.exp lam * Real.sinh lam / lam
    minAvgErrorProb p n m ≤
      (m : ℝ) ^ (a - 1) *
      (2 : ℝ) ^ (-(n : ℝ) * min (zeroRateExp p) (B_func p a)) *
      Real.exp (κ * (A / 2 + (n : ℝ) * (2 / (A * η) + K_lam * η))) :=
  @BscFeedbackReliability.bsc_feedback_finite_achievability m n hm p a A η hp0 hp1 ha hA hη0 hη1

-- bsc_feedback_achievability
example {p R ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 < R) (hRC : R < bscCapacity p) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      tangentBound p R - ε ≤ -(log2 (minAvgErrorProb p n (msgCount n R))) / (n : ℝ) :=
  @BscFeedbackReliability.bsc_feedback_achievability p R ε hp0 hp1 hR0 hRC hε

-- Analytics.lean

-- binEntropy_zero
example : binEntropy 0 = 0 :=
  @BscFeedbackReliability.binEntropy_zero

-- binEntropy_one
example : binEntropy 1 = 0 :=
  @BscFeedbackReliability.binEntropy_one

-- binEntropy_half
example : binEntropy (1 / 2) = 1 :=
  @BscFeedbackReliability.binEntropy_half

-- log2_inv
example (x : ℝ) : log2 x⁻¹ = -log2 x :=
  @BscFeedbackReliability.log2_inv x

-- hasDerivAt_binEntropy
example {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt binEntropy (log2 ((1 - x) / x)) x :=
  @BscFeedbackReliability.hasDerivAt_binEntropy x hx0 hx1

-- continuousOn_mul_log_nonneg
example : ContinuousOn (fun x : ℝ => x * Real.log x) (Set.Ici 0) :=
  @BscFeedbackReliability.continuousOn_mul_log_nonneg

-- continuousOn_binEntropy
example : ContinuousOn binEntropy (Set.Icc (0 : ℝ) 1) :=
  @BscFeedbackReliability.continuousOn_binEntropy

-- strictMonoOn_binEntropy
example : StrictMonoOn binEntropy (Set.Icc (0 : ℝ) (1 / 2)) :=
  @BscFeedbackReliability.strictMonoOn_binEntropy

-- binEntropy_nonneg
example {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) : 0 ≤ binEntropy x :=
  @BscFeedbackReliability.binEntropy_nonneg x hx0 hx1

-- binEntropy_le_one
example {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) : binEntropy x ≤ 1 :=
  @BscFeedbackReliability.binEntropy_le_one x hx0 hx1

-- bscCapacity_pos
example {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) : 0 < bscCapacity p :=
  @BscFeedbackReliability.bscCapacity_pos p hp0 hp1

-- bscCapacity_lt_one
example {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) : bscCapacity p < 1 :=
  @BscFeedbackReliability.bscCapacity_lt_one p hp0 hp1

-- exists_unique_binEntropy_eq
example {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∃! z ∈ Set.Icc (0 : ℝ) (1 / 2), binEntropy z = y :=
  @BscFeedbackReliability.exists_unique_binEntropy_eq y hy0 hy1

-- h2InvLeft_eq_of_eq
example {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) :
    h2InvLeft (binEntropy z) = z :=
  @BscFeedbackReliability.h2InvLeft_eq_of_eq z hz0 hz1

-- h2InvLeft_mem
example {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    h2InvLeft y ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ binEntropy (h2InvLeft y) = y :=
  @BscFeedbackReliability.h2InvLeft_mem y hy0 hy1

-- klBernBits_self
example {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : klBernBits p p = 0 :=
  @BscFeedbackReliability.klBernBits_self p hp0 hp1

-- continuousOn_klBernBits
example {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ContinuousOn (fun z => klBernBits z p) (Set.Ioo 0 1) :=
  @BscFeedbackReliability.continuousOn_klBernBits p hp0 hp1

-- hasDerivAt_klBernBits
example {p z : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hz0 : 0 < z) (hz1 : z < 1) :
    HasDerivAt (fun t => klBernBits t p) (log2 (z * (1 - p) / ((1 - z) * p))) z :=
  @BscFeedbackReliability.hasDerivAt_klBernBits p z hp0 hp1 hz0 hz1

-- strictMonoOn_klBernBits
example {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    StrictMonoOn (fun z => klBernBits z p) (Set.Icc p (1 / 2)) :=
  @BscFeedbackReliability.strictMonoOn_klBernBits p hp0 hp1

-- zParam_bounds
example {p a : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (ha : 1 ≤ a) :
    p ≤ zParam p a ∧ zParam p a < 1 / 2 :=
  @BscFeedbackReliability.zParam_bounds p a hp0 hp1 ha

-- zParam_one
example {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) : zParam p 1 = p :=
  @BscFeedbackReliability.zParam_one p hp0 hp1

-- RParam_one
example {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) : RParam p 1 = bscCapacity p :=
  @BscFeedbackReliability.RParam_one p hp0 hp1

-- RParam_eq_tanh
example {p a : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (ha : 0 < a) :
    let v := kappa p / a
    RParam p a = (v * Real.tanh v - logCosh v) / Real.log 2 :=
  @BscFeedbackReliability.RParam_eq_tanh p a hp0 hp1 ha

-- hasDerivAt_B_func
example {p a : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (ha : 0 < a) :
    HasDerivAt (B_func p) (RParam p a) a :=
  @BscFeedbackReliability.hasDerivAt_B_func p a hp0 hp1 ha

-- spherePackingExp_RParam
example {p a : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (ha : 1 ≤ a) :
    spherePackingExp p (RParam p a) = B_func p a - (a - 1) * RParam p a :=
  @BscFeedbackReliability.spherePackingExp_RParam p a hp0 hp1 ha

-- RParam_pos
example {p a : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (ha : 1 ≤ a) :
    0 < RParam p a :=
  @BscFeedbackReliability.RParam_pos p a hp0 hp1 ha

-- strictAntiOn_RParam
example {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    StrictAntiOn (RParam p) (Set.Ici 1) :=
  @BscFeedbackReliability.strictAntiOn_RParam p hp0 hp1

-- continuousOn_RParam
example {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    ContinuousOn (RParam p) (Set.Ici 1) :=
  @BscFeedbackReliability.continuousOn_RParam p hp0 hp1

-- tendsto_RParam_atTop
example {p : ℝ} :
    Filter.Tendsto (RParam p) Filter.atTop (nhds 0) :=
  @BscFeedbackReliability.tendsto_RParam_atTop p

-- exists_unique_RParam_eq
example {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 < R) (hRC : R < bscCapacity p) :
    ∃ a : ℝ, 1 < a ∧ RParam p a = R :=
  @BscFeedbackReliability.exists_unique_RParam_eq p R hp0 hp1 hR0 hRC

-- strictMonoOn_B_func
example {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    StrictMonoOn (B_func p) (Set.Ici 1) :=
  @BscFeedbackReliability.strictMonoOn_B_func p hp0 hp1

-- B_func_one
example (p : ℝ) : B_func p 1 = 0 :=
  @BscFeedbackReliability.B_func_one p

-- tendsto_B_func_atTop
example {p : ℝ} :
    Filter.Tendsto (B_func p) Filter.atTop (nhds (logCosh (kappa p) / Real.log 2)) :=
  @BscFeedbackReliability.tendsto_B_func_atTop p

-- exists_unique_aStar
example {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    ∃ aStar : ℝ, 3 < aStar ∧ B_func p aStar = zeroRateExp p :=
  @BscFeedbackReliability.exists_unique_aStar p hp0 hp1

-- B_func_le_tangent
example {p a b : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    B_func p b ≤ B_func p a + RParam p a * (b - a) :=
  @BscFeedbackReliability.B_func_le_tangent p a b hp0 hp1 ha hb

-- dual_le_primal
example {p R t a : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 < R) (_hRC : R < bscCapacity p)
    (ht0 : R / bscCapacity p ≤ t) (ht1 : t ≤ 1) (ha : 1 ≤ a) :
    min (zeroRateExp p) (B_func p a) - (a - 1) * R ≤
      (1 - t) * zeroRateExp p + t * spherePackingExp p (R / t) :=
  @BscFeedbackReliability.dual_le_primal p R t a hp0 hp1 hR0 _hRC ht0 ht1 ha

-- tangentBound_eq_piecewise
example {p R aStar : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 < R) (hRC : R < bscCapacity p)
    (haStar1 : 1 < aStar) (haStarEq : B_func p aStar = zeroRateExp p) :
    tangentBound p R =
      if R ≤ RParam p aStar then zeroRateExp p - (aStar - 1) * R
      else spherePackingExp p R :=
  @BscFeedbackReliability.tangentBound_eq_piecewise p R aStar hp0 hp1 hR0 hRC haStar1 haStarEq

-- exists_dual_attaining_tangentBound
example {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 < R) (hRC : R < bscCapacity p) :
    ∃ a : ℝ, 1 ≤ a ∧ min (zeroRateExp p) (B_func p a) - (a - 1) * R = tangentBound p R :=
  @BscFeedbackReliability.exists_dual_attaining_tangentBound p R hp0 hp1 hR0 hRC

-- binom_term_le_mode
example {j k : ℕ} (hk0 : 0 < k) (hkj : k < j) :
    let q : ℝ := (k : ℝ) / (j : ℝ)
    ∀ r : ℕ, r ≤ j →
      (Nat.choose j r : ℝ) * q ^ r * (1 - q) ^ (j - r) ≤
        (Nat.choose j k : ℝ) * q ^ k * (1 - q) ^ (j - k) :=
  @BscFeedbackReliability.binom_term_le_mode j k hk0 hkj

-- choose_mul_mode_ge
example {j k : ℕ} (hk0 : 0 < k) (hkj : k < j) :
    let q : ℝ := (k : ℝ) / (j : ℝ)
    (1 : ℝ) / ((j : ℝ) + 1) ≤ (Nat.choose j k : ℝ) * q ^ k * (1 - q) ^ (j - k) :=
  @BscFeedbackReliability.choose_mul_mode_ge j k hk0 hkj

-- choose_ge_two_pow_entropy
example {j k : ℕ} (hk0 : 0 < k) (hkj : k < j) :
    (1 : ℝ) / ((j : ℝ) + 1) * (2 : ℝ) ^ ((j : ℝ) * binEntropy ((k : ℝ) / (j : ℝ))) ≤
      (Nat.choose j k : ℝ) :=
  @BscFeedbackReliability.choose_ge_two_pow_entropy j k hk0 hkj

-- choose_mul_bsc_ge
example {j k : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hk0 : 0 < k) (hkj : k < j) :
    (1 : ℝ) / ((j : ℝ) + 1) * (2 : ℝ) ^ (-((j : ℝ) * klBernBits ((k : ℝ) / (j : ℝ)) p)) ≤
      (Nat.choose j k : ℝ) * p ^ k * (1 - p) ^ (j - k) :=
  @BscFeedbackReliability.choose_mul_bsc_ge j k p hp0 hp1 hk0 hkj

-- Converse.lean

-- outputToFlip_snoc_init
example {m j : ℕ} (enc : FeedbackEncoder m (j + 1)) (i : Fin m)
    (y₀ : Fin j → Bool) (b : Bool) :
    Fin.init (outputToFlip enc i (Fin.snoc y₀ b)) = outputToFlip (initEncoder enc) i y₀ :=
  @BscFeedbackReliability.outputToFlip_snoc_init m j enc i y₀ b

-- outputToFlip_flipToOutput
example {m : ℕ} :
    ∀ {j : ℕ} (enc : FeedbackEncoder m j) (i : Fin m) (z : Fin j → Bool),
      outputToFlip enc i (flipToOutput enc i z) = z :=
  @BscFeedbackReliability.outputToFlip_flipToOutput m

-- flipToOutput_outputToFlip
example {m : ℕ} :
    ∀ {j : ℕ} (enc : FeedbackEncoder m j) (i : Fin m) (y : Fin j → Bool),
      flipToOutput enc i (outputToFlip enc i y) = y :=
  @BscFeedbackReliability.flipToOutput_outputToFlip m

-- mismatchCount_eq_card_flip
example {m j : ℕ} (enc : FeedbackEncoder m j) (i : Fin m)
    (y : Fin j → Bool) :
    mismatchCount enc i y =
      (Finset.univ.filter fun t : Fin j => outputToFlip enc i y t = true).card :=
  @BscFeedbackReliability.mismatchCount_eq_card_flip m j enc i y

-- card_bool_weight
example (j k : ℕ) :
    (Finset.univ.filter fun z : Fin j → Bool =>
      (Finset.univ.filter fun t : Fin j => z t = true).card = k).card = Nat.choose j k :=
  @BscFeedbackReliability.card_bool_weight j k

-- card_output_mismatch_eq_choose
example {m j : ℕ} (enc : FeedbackEncoder m j) (i : Fin m) (k : ℕ) :
    (Finset.univ.filter fun y : Fin j → Bool => mismatchCount enc i y = k).card =
      Nat.choose j k :=
  @BscFeedbackReliability.card_output_mismatch_eq_choose m j enc i k

-- sum_prefix_mismatch_eq_choose
example {m j : ℕ} (enc : FeedbackEncoder m j) (k : ℕ) :
    ∑ y : Fin j → Bool,
      (Finset.univ.filter fun i : Fin m => mismatchCount enc i y = k).card =
      m * Nat.choose j k :=
  @BscFeedbackReliability.sum_prefix_mismatch_eq_choose m j enc k

def baseline_splitBitsEquiv {j n : ℕ} (hj : j ≤ n) :
    (Fin n → Bool) ≃ (Fin j → Bool) × (Fin (n - j) → Bool) where
  toFun y := (fun t => y ⟨t.1, lt_of_lt_of_le t.2 hj⟩,
              fun t => y ⟨j + t.1, by omega⟩)
  invFun p := joinBits hj p.1 p.2
  left_inv y := by
    ext t
    simp only [joinBits]
    split_ifs with h
    · rfl
    · congr 1; ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨p1, p2⟩
    refine Prod.ext ?_ ?_
    · ext t; simp [joinBits, t.2]
    · ext t
      simp only [joinBits]
      have hnot : ¬(j + t.1 < j) := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1; ext; dsimp; omega

example : @splitBitsEquiv = @baseline_splitBitsEquiv := rfl

def baseline_prefixEnc {m j n : ℕ} (enc : FeedbackEncoder m n) (hj : j ≤ n) : FeedbackEncoder m j :=
  fun t i y_prev => enc ⟨t.1, lt_of_lt_of_le t.2 hj⟩ i y_prev

example : @prefixEnc = @baseline_prefixEnc := rfl

def baseline_suffixEnc {m j n : ℕ} (enc : FeedbackEncoder m n) (hj : j ≤ n)
    (y₁ : Fin j → Bool) : FeedbackEncoder m (n - j) :=
  fun t i y₂_prev =>
    enc ⟨j + t.1, by omega⟩ i
      (fun r => if h : r.1 < j then y₁ ⟨r.1, h⟩ else
          y₂_prev ⟨r.1 - j, by have hr : r.1 < j + t.1 := r.2; have ht := t.2; omega⟩)

example : @suffixEnc = @baseline_suffixEnc := rfl

-- enc_eq_of_fin_eq
example {m n : ℕ} (enc : FeedbackEncoder m n) (i : Fin m)
    {t1 t2 : Fin n} (ht : t1 = t2) {y1 : Fin t1.1 → Bool} {y2 : Fin t2.1 → Bool}
    (hy : ∀ (k : ℕ) (h1 : k < t1.1) (h2 : k < t2.1), y1 ⟨k, h1⟩ = y2 ⟨k, h2⟩) :
    enc t1 i y1 = enc t2 i y2 :=
  @BscFeedbackReliability.enc_eq_of_fin_eq m n enc i t1 t2 ht y1 y2 hy

-- bscProb_joinBits
example {m j n : ℕ} (hj : j ≤ n) (p : ℝ)
    (enc : FeedbackEncoder m n) (i : Fin m)
    (y₁ : Fin j → Bool) (y₂ : Fin (n - j) → Bool) :
    bscProb p enc i (joinBits hj y₁ y₂) =
      bscProb p (prefixEnc enc hj) i y₁ * bscProb p (suffixEnc enc hj y₁) i y₂ :=
  @BscFeedbackReliability.bscProb_joinBits m j n hj p enc i y₁ y₂

-- triplet_converse_bound
example {m n j k : ℕ} (hm : 0 < m) (hkj : k ≤ j) (hjn : j ≤ n)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (enc : FeedbackEncoder m n) (dec : Decoder m n) :
    minAvgErrorProb p (n - j) 3 * p ^ k * (1 - p) ^ (j - k) *
      max 0 ((Nat.choose j k : ℝ) - (2 : ℝ) ^ (j + 1) / (m : ℝ)) ≤
      avgErrorProb p enc dec :=
  @BscFeedbackReliability.triplet_converse_bound m n j k hm hkj hjn p hp0 hp1 enc dec

-- tendsto_log2_linear_div_n
example {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun n : ℕ => log2 (2 * ((n : ℝ) + 1) / c) / (n : ℝ))
      Filter.atTop (nhds 0) :=
  @BscFeedbackReliability.tendsto_log2_linear_div_n c hc

-- bsc_feedback_converse_at_t
example {p R t ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 < R) (hRC : R < bscCapacity p)
    (ht0 : R / bscCapacity p ≤ t) (ht1 : t ≤ 1) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      -(log2 (minAvgErrorProb p n (msgCount n R))) / (n : ℝ) ≤
        (1 - t) * zeroRateExp p + t * spherePackingExp p (R / t) + ε :=
  @BscFeedbackReliability.bsc_feedback_converse_at_t p R t ε hp0 hp1 hR0 hRC ht0 ht1 hε

-- bsc_feedback_converse
example {p R ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 < R) (hRC : R < bscCapacity p) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      -(log2 (minAvgErrorProb p n (msgCount n R))) / (n : ℝ) ≤ tangentBound p R + ε :=
  @BscFeedbackReliability.bsc_feedback_converse p R ε hp0 hp1 hR0 hRC hε

-- Defs.lean

-- log2_pos_denom
example : 0 < Real.log 2 :=
  @BscFeedbackReliability.log2_pos_denom

-- log2_zero
example : log2 0 = 0 :=
  @BscFeedbackReliability.log2_zero

-- log2_one
example : log2 1 = 0 :=
  @BscFeedbackReliability.log2_one

-- log2_two
example : log2 2 = 1 :=
  @BscFeedbackReliability.log2_two

-- log2_mul
example {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log2 (x * y) = log2 x + log2 y :=
  @BscFeedbackReliability.log2_mul x y hx hy

-- log2_div
example {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log2 (x / y) = log2 x - log2 y :=
  @BscFeedbackReliability.log2_div x y hx hy

-- log2_pow
example (x : ℝ) (k : ℕ) : log2 (x ^ k) = (k : ℝ) * log2 x :=
  @BscFeedbackReliability.log2_pow x k

-- log2_rpow
example {x : ℝ} (hx : 0 < x) (r : ℝ) : log2 (x ^ r) = r * log2 x :=
  @BscFeedbackReliability.log2_rpow x hx r

-- log2_two_rpow
example (r : ℝ) : log2 ((2 : ℝ) ^ r) = r :=
  @BscFeedbackReliability.log2_two_rpow r

-- log2_le_log2
example {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log2 x ≤ log2 y :=
  @BscFeedbackReliability.log2_le_log2 x y hx hxy

-- log2_lt_log2
example {x y : ℝ} (hx : 0 < x) (hxy : x < y) : log2 x < log2 y :=
  @BscFeedbackReliability.log2_lt_log2 x y hx hxy

-- sortedDesc_antitone
example {m : ℕ} (x : Fin m → ℝ) : Antitone (sortedDesc x) :=
  @BscFeedbackReliability.sortedDesc_antitone m x

-- sortedDesc_zero_ge
example {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ) (i : Fin m) :
    x i ≤ sortedDesc x ⟨0, hm⟩ :=
  @BscFeedbackReliability.sortedDesc_zero_ge m hm x i

def baseline_finSuccBoolEquiv (n : ℕ) : (Fin (n + 1) → Bool) ≃ (Fin n → Bool) × Bool where
  toFun y := (Fin.init y, y (Fin.last n))
  invFun p := Fin.snoc p.1 p.2
  left_inv y := Fin.snoc_init_self y
  right_inv p := by
    ext i
    · simp [Fin.init]
    · simp

example : @finSuccBoolEquiv = @baseline_finSuccBoolEquiv := rfl

-- sum_fin_succ_bool
example {n : ℕ} (F : (Fin (n + 1) → Bool) → ℝ) :
    ∑ y : Fin (n + 1) → Bool, F y =
      ∑ y₀ : Fin n → Bool, (F (Fin.snoc y₀ false) + F (Fin.snoc y₀ true)) :=
  @BscFeedbackReliability.sum_fin_succ_bool n F

-- prefixOf_snoc_castSucc
example {n : ℕ} (y₀ : Fin n → Bool) (b : Bool) (j : Fin n) :
    prefixOf (Fin.snoc y₀ b) j.castSucc = prefixOf y₀ j :=
  @BscFeedbackReliability.prefixOf_snoc_castSucc n y₀ b j

-- prefixOf_snoc_last
example {n : ℕ} (y₀ : Fin n → Bool) (b : Bool) :
    prefixOf (Fin.snoc y₀ b) (Fin.last n) = y₀ :=
  @BscFeedbackReliability.prefixOf_snoc_last n y₀ b

-- bscProb_snoc
example {m n : ℕ} (p : ℝ) (enc : FeedbackEncoder m (n + 1))
    (i : Fin m) (y₀ : Fin n → Bool) (b : Bool) :
    bscProb p enc i (Fin.snoc y₀ b) =
      bscProb p (initEncoder enc) i y₀ *
        (if b = enc (Fin.last n) i y₀ then (1 - p) else p) :=
  @BscFeedbackReliability.bscProb_snoc m n p enc i y₀ b

-- bscProb_nonneg
example {m n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (enc : FeedbackEncoder m n) (i : Fin m) (y : Fin n → Bool) :
    0 ≤ bscProb p enc i y :=
  @BscFeedbackReliability.bscProb_nonneg m n p hp0 hp1 enc i y

-- sum_bscProb_eq_one
example {m n : ℕ} (p : ℝ) (enc : FeedbackEncoder m n) (i : Fin m) :
    ∑ y : Fin n → Bool, bscProb p enc i y = 1 :=
  @BscFeedbackReliability.sum_bscProb_eq_one m n p enc i

-- mismatchCount_le
example {m n : ℕ} (enc : FeedbackEncoder m n) (i : Fin m)
    (y : Fin n → Bool) : mismatchCount enc i y ≤ n :=
  @BscFeedbackReliability.mismatchCount_le m n enc i y

-- bscProb_eq_pow
example {m n : ℕ} (p : ℝ) (enc : FeedbackEncoder m n)
    (i : Fin m) (y : Fin n → Bool) :
    bscProb p enc i y =
      p ^ (mismatchCount enc i y) * (1 - p) ^ (n - mismatchCount enc i y) :=
  @BscFeedbackReliability.bscProb_eq_pow m n p enc i y

-- kappa_pos
example {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) : 0 < kappa p :=
  @BscFeedbackReliability.kappa_pos p hp0 hp1

-- exp_kappa
example {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    Real.exp (kappa p) = Real.sqrt ((1 - p) / p) :=
  @BscFeedbackReliability.exp_kappa p hp0 hp1

-- exp_neg_kappa
example {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    Real.exp (-kappa p) = Real.sqrt (p / (1 - p)) :=
  @BscFeedbackReliability.exp_neg_kappa p hp0 hp1

-- cosh_kappa
example {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    Real.cosh (kappa p) = 1 / (2 * Real.sqrt (p * (1 - p))) :=
  @BscFeedbackReliability.cosh_kappa p hp0 hp1

-- two_sqrt_pq_mul_cosh_kappa
example {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    2 * Real.sqrt (p * (1 - p)) * Real.cosh (kappa p) = 1 :=
  @BscFeedbackReliability.two_sqrt_pq_mul_cosh_kappa p hp0 hp1

-- zeroRateExp_eq_logCosh
example {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    zeroRateExp p = (logCosh (kappa p) - logCosh (kappa p / 3)) / Real.log 2 :=
  @BscFeedbackReliability.zeroRateExp_eq_logCosh p hp0 hp1

-- bscProb_eq_exp_score
example {m n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (enc : FeedbackEncoder m n) (i : Fin m) (y : Fin n → Bool) :
    bscProb p enc i y =
      (Real.sqrt (p * (1 - p))) ^ n * Real.exp (kappa p * scoreOf enc y i) :=
  @BscFeedbackReliability.bscProb_eq_exp_score m n p hp0 hp1 enc i y

-- avgErrorProb_mlDecoder
example {m n : ℕ} (hm : 0 < m) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (enc : FeedbackEncoder m n) :
    avgErrorProb p enc (mlDecoder hm enc) =
      ((2 * Real.sqrt (p * (1 - p))) ^ n / (m : ℝ)) *
        ((1 / (2 : ℝ) ^ n) * ∑ y : Fin n → Bool,
          ∑ k ∈ Finset.univ.filter (fun k : Fin m => 0 < k.val),
            Real.exp (kappa p * sortedDesc (scoreOf enc y) k)) :=
  @BscFeedbackReliability.avgErrorProb_mlDecoder m n hm p hp0 hp1 enc

-- avgErrorProb_nonneg
example {m n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (enc : FeedbackEncoder m n) (dec : Decoder m n) :
    0 ≤ avgErrorProb p enc dec :=
  @BscFeedbackReliability.avgErrorProb_nonneg m n p hp0 hp1 enc dec

-- minAvgErrorProb_le
example {m n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (enc : FeedbackEncoder m n) (dec : Decoder m n) :
    minAvgErrorProb p n m ≤ avgErrorProb p enc dec :=
  @BscFeedbackReliability.minAvgErrorProb_le m n p hp0 hp1 enc dec

-- minAvgErrorProb_nonneg
example {m n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ minAvgErrorProb p n m :=
  @BscFeedbackReliability.minAvgErrorProb_nonneg m n p hp0 hp1

-- le_minAvgErrorProb
example {m n : ℕ} (hm : 0 < m) {p c : ℝ}
    (h : ∀ (enc : FeedbackEncoder m n) (dec : Decoder m n), c ≤ avgErrorProb p enc dec) :
    c ≤ minAvgErrorProb p n m :=
  @BscFeedbackReliability.le_minAvgErrorProb m n hm p c h

-- avgErrorProb_mlDecoder_le
example {m n : ℕ} (hm : 0 < m) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (enc : FeedbackEncoder m n) (dec : Decoder m n) :
    avgErrorProb p enc (mlDecoder hm enc) ≤ avgErrorProb p enc dec :=
  @BscFeedbackReliability.avgErrorProb_mlDecoder_le m n hm p hp0 hp1 enc dec

-- HybridPotential.lean

-- simplex_nonempty
example {m : ℕ} (hm : 0 < m) : (simplex m).Nonempty :=
  @BscFeedbackReliability.simplex_nonempty m hm

-- continuous_finset_sum_local
example {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) :=
  @BscFeedbackReliability.continuous_finset_sum_local α ι inferInstance s f hf

-- continuousOn_finset_sum_local
example {α ι : Type*} [TopologicalSpace α]
    {S : Set α} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) S :=
  @BscFeedbackReliability.continuousOn_finset_sum_local α ι inferInstance S s f hf

-- isCompact_simplex
example (m : ℕ) : IsCompact (simplex m) :=
  @BscFeedbackReliability.isCompact_simplex m

-- continuousOn_conjObj
example {m : ℕ} (lam A : ℝ) (u : Fin m → ℝ) :
    ContinuousOn (conjObj lam A u) (simplex m) :=
  @BscFeedbackReliability.continuousOn_conjObj m lam A u

-- exists_maximizer_conjK
example {m : ℕ} (hm : 0 < m) (lam A : ℝ) (u : Fin m → ℝ) :
    ∃ π ∈ simplex m, conjObj lam A u π = conjK lam A u ∧
      ∀ ν ∈ simplex m, conjObj lam A u ν ≤ conjObj lam A u π :=
  @BscFeedbackReliability.exists_maximizer_conjK m hm lam A u

-- conjObj_le_conjK
example {m : ℕ} (hm : 0 < m) (lam A : ℝ) (u : Fin m → ℝ)
    {ν : Fin m → ℝ} (hν : ν ∈ simplex m) :
    conjObj lam A u ν ≤ conjK lam A u :=
  @BscFeedbackReliability.conjObj_le_conjK m hm lam A u ν hν

-- conjK_add_const
example {m : ℕ} (hm : 0 < m) (lam A c : ℝ) (u : Fin m → ℝ) :
    conjK lam A (fun i => u i + c) = conjK lam A u + c :=
  @BscFeedbackReliability.conjK_add_const m hm lam A c u

-- conjK_sub_le_l1
example {m : ℕ} (hm : 0 < m) (lam A : ℝ) (u u' : Fin m → ℝ) :
    conjK lam A u' - conjK lam A u ≤ ∑ i : Fin m, |u' i - u i| :=
  @BscFeedbackReliability.conjK_sub_le_l1 m hm lam A u u'

-- continuous_conjK
example {m : ℕ} (hm : 0 < m) (lam A : ℝ) : Continuous (conjK (m := m) lam A) :=
  @BscFeedbackReliability.continuous_conjK m hm lam A

-- perturb2_mem_simplex
example {m : ℕ} {π : Fin m → ℝ} (hπ : π ∈ simplex m)
    {i j : Fin m} (hij : i ≠ j) {t : ℝ} (ht1 : -π i ≤ t) (ht2 : t ≤ π j) :
    perturb2 π i j t ∈ simplex m :=
  @BscFeedbackReliability.perturb2_mem_simplex m π hπ i j hij t ht1 ht2

-- conjObj_perturb2_sub
example {m : ℕ} (lam A : ℝ) (u π : Fin m → ℝ)
    {i j : Fin m} (hij : i ≠ j) (t : ℝ) :
    conjObj lam A u (perturb2 π i j t) - conjObj lam A u π =
      t * (u i - u j)
      - lam⁻¹ * (((π i + t) * Real.log (π i + t) - π i * Real.log (π i)) +
                 ((π j - t) * Real.log (π j - t) - π j * Real.log (π j)))
      - (A / 2) * (2 * t ^ 2 + 2 * t * (π i - π j)) :=
  @BscFeedbackReliability.conjObj_perturb2_sub m lam A u π i j hij t

-- maximizer_pos
example {m : ℕ} {lam A : ℝ} (hlam : 0 < lam) (hA : 0 < A)
    {u π : Fin m → ℝ} (hπ : π ∈ simplex m)
    (hmax : ∀ ν ∈ simplex m, conjObj lam A u ν ≤ conjObj lam A u π) :
    ∀ i : Fin m, 0 < π i :=
  @BscFeedbackReliability.maximizer_pos m lam A hlam hA u π hπ hmax

-- maximizer_kkt
example {m : ℕ} {lam A : ℝ} (hlam : 0 < lam) (hA : 0 < A)
    {u π : Fin m → ℝ} (hπ : π ∈ simplex m)
    (hmax : ∀ ν ∈ simplex m, conjObj lam A u ν ≤ conjObj lam A u π) :
    ∀ i j : Fin m,
      u i - lam⁻¹ * (Real.log (π i) + 1) - A * π i =
      u j - lam⁻¹ * (Real.log (π j) + 1) - A * π j :=
  @BscFeedbackReliability.maximizer_kkt m lam A hlam hA u π hπ hmax

-- klScalar_nonneg
example {v w : ℝ} (hv : 0 ≤ v) (hw : 0 < w) : 0 ≤ klScalar v w :=
  @BscFeedbackReliability.klScalar_nonneg v w hv hw

-- fenchel_klScalar
example {lam r v w : ℝ} (hlam : 0 < lam) (hv : 0 ≤ v) (hw : 0 < w) :
    v * r - lam⁻¹ * klScalar v w ≤ (w / lam) * (Real.exp (lam * r) - 1) :=
  @BscFeedbackReliability.fenchel_klScalar lam r v w hlam hv hw

-- bregman_conjObj_eq
example {m : ℕ} (hm : 0 < m) {lam A : ℝ} (hlam : 0 < lam) (hA : 0 < A)
    {u π : Fin m → ℝ} (hπ : π ∈ simplex m)
    (hmax : ∀ ν ∈ simplex m, conjObj lam A u ν ≤ conjObj lam A u π)
    {ν : Fin m → ℝ} (hν : ν ∈ simplex m) (v : Fin m → ℝ) :
    conjObj lam A (fun i => u i + v i) ν - conjObj lam A u π =
      (∑ i : Fin m, ν i * v i)
      - lam⁻¹ * (∑ i : Fin m, klScalar (ν i) (π i))
      - (A / 2) * (∑ i : Fin m, (ν i - π i) ^ 2) :=
  @BscFeedbackReliability.bregman_conjObj_eq m hm lam A hlam hA u π hπ hmax ν hν v

-- conjK_smooth
example {m : ℕ} (hm : 0 < m) {lam A : ℝ} (hlam : 0 < lam) (hA : 0 < A)
    {u π : Fin m → ℝ} (hπ : π ∈ simplex m)
    (heq : conjObj lam A u π = conjK lam A u)
    (hmax : ∀ ν ∈ simplex m, conjObj lam A u ν ≤ conjObj lam A u π)
    (v : Fin m → ℝ) :
    conjK lam A (fun i => u i + v i) - conjK lam A u ≤
      (∑ i : Fin m, π i * v i) + (1 / (2 * A)) * ∑ i : Fin m, (v i) ^ 2 :=
  @BscFeedbackReliability.conjK_smooth m hm lam A hlam hA u π hπ heq hmax v

-- conjK_step_split
example {m : ℕ} (hm : 0 < m) {lam A : ℝ} (hlam : 0 < lam) (hA : 0 < A)
    {u π : Fin m → ℝ} (hπ : π ∈ simplex m)
    (heq : conjObj lam A u π = conjK lam A u)
    (hmax : ∀ ν ∈ simplex m, conjObj lam A u ν ≤ conjObj lam A u π)
    (H : Finset (Fin m)) (s : Fin m → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (b : ℝ) (hb : b = 1 ∨ b = -1) :
    let B := Hᶜ
    let D := ∑ i ∈ H, π i * s i
    let T := ∑ i ∈ B, π i
    let z := ∑ i ∈ B, π i * s i
    conjK lam A (fun i => u i + b * s i) - conjK lam A u ≤
      b * D + (if T = 0 then 0 else
        (T / lam) * Real.log (Real.cosh lam + b * (z / T) * Real.sinh lam)) +
      (2 * (H.card : ℝ)) / A :=
  @BscFeedbackReliability.conjK_step_split m hm lam A hlam hA u π hπ heq hmax H s hs b hb

noncomputable def baseline_orderPot {m : ℕ} (hm : 2 ≤ m) (y : Fin m → ℝ) : ℝ :=
  (1 / 3) * sortedDesc y ⟨0, by omega⟩ + (2 / 3) * sortedDesc y ⟨1, by omega⟩

example : @orderPot = @baseline_orderPot := rfl

-- antitone_le_of_perm_le
example {m : ℕ} {a b : Fin m → ℝ}
    (ha : Antitone a) (hb : Antitone b) (π : Equiv.Perm (Fin m))
    (hle : ∀ j, a j ≤ b (π j)) :
    ∀ k : Fin m, a k ≤ b k :=
  @BscFeedbackReliability.antitone_le_of_perm_le m a b ha hb π hle

-- sortedDesc_mono
example {m : ℕ} {y z : Fin m → ℝ} (hyz : ∀ i, y i ≤ z i) (k : Fin m) :
    sortedDesc y k ≤ sortedDesc z k :=
  @BscFeedbackReliability.sortedDesc_mono m y z hyz k

-- sortedDesc_add_const
example {m : ℕ} (y : Fin m → ℝ) (c : ℝ) (k : Fin m) :
    sortedDesc (fun i => y i + c) k = sortedDesc y k + c :=
  @BscFeedbackReliability.sortedDesc_add_const m y c k

-- continuous_sortedDesc
example {m : ℕ} (k : Fin m) : Continuous (fun y : Fin m → ℝ => sortedDesc y k) :=
  @BscFeedbackReliability.continuous_sortedDesc m k

-- continuous_orderPot
example {m : ℕ} (hm : 2 ≤ m) : Continuous (orderPot hm) :=
  @BscFeedbackReliability.continuous_orderPot m hm

-- orderPot_add_const
example {m : ℕ} (hm : 2 ≤ m) (y : Fin m → ℝ) (c : ℝ) :
    orderPot hm (fun i => y i + c) = orderPot hm y + c :=
  @BscFeedbackReliability.orderPot_add_const m hm y c

-- conjK_ge_neg_half_A
example {m : ℕ} (hm : 0 < m) (lam A : ℝ) {u : Fin m → ℝ}
    {i₀ : Fin m} (hi₀ : u i₀ = 0) :
    -(A / 2) ≤ conjK lam A u :=
  @BscFeedbackReliability.conjK_ge_neg_half_A m hm lam A u i₀ hi₀

-- exists_minimizer_hybridPot
example {m : ℕ} (hm : 2 ≤ m) {lam A : ℝ} (hlam : 0 < lam) (hA : 0 < A)
    (x : Fin m → ℝ) :
    ∃ y : Fin m → ℝ,
      orderPot hm y + conjK lam A (fun i => x i - y i) = hybridPot hm lam A x ∧
      ∀ z : Fin m → ℝ, orderPot hm y + conjK lam A (fun i => x i - y i) ≤
        orderPot hm z + conjK lam A (fun i => x i - z i) :=
  @BscFeedbackReliability.exists_minimizer_hybridPot m hm lam A hlam hA x

-- hybridPot_le
example {m : ℕ} (hm : 2 ≤ m) {lam A : ℝ} (hlam : 0 < lam) (hA : 0 < A)
    (x y : Fin m → ℝ) :
    hybridPot hm lam A x ≤ orderPot hm y + conjK lam A (fun i => x i - y i) :=
  @BscFeedbackReliability.hybridPot_le m hm lam A hlam hA x y

-- hybridPot_zero_le
example {m : ℕ} (hm : 2 ≤ m) {lam A : ℝ} (hlam : 0 < lam) (hA : 0 < A) :
    hybridPot hm lam A (fun _ => 0) ≤ lam⁻¹ * Real.log (m : ℝ) :=
  @BscFeedbackReliability.hybridPot_zero_le m hm lam A hlam hA

-- sum_exp_tail_le_hybridPot
example {m : ℕ} (hm : 2 ≤ m) {lam κ A : ℝ}
    (hlam : 0 < lam) (hA : 0 < A) (ha : lam ≤ κ) (x : Fin m → ℝ) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin m => 0 < k.val),
      Real.exp (κ * sortedDesc x k) ≤
      Real.exp (κ * (hybridPot hm lam A x + A / 2)) :=
  @BscFeedbackReliability.sum_exp_tail_le_hybridPot m hm lam κ A hlam hA ha x

-- orderPot_update_le_top2
example {m : ℕ} (hm : 2 ≤ m) (y : Fin m → ℝ) (i : Fin m)
    {h : ℝ} (hh : 0 ≤ h) :
    (sortedDesc y ⟨0, by omega⟩ = sortedDesc y ⟨1, by omega⟩ →
      orderPot hm (Function.update y i (y i + h)) ≤ orderPot hm y + (1 / 3) * h) ∧
    (sortedDesc y ⟨1, by omega⟩ < sortedDesc y ⟨0, by omega⟩ →
      h ≤ sortedDesc y ⟨0, by omega⟩ - sortedDesc y ⟨1, by omega⟩ →
      (i = descPerm y ⟨0, by omega⟩ →
        orderPot hm (Function.update y i (y i + h)) ≤ orderPot hm y + (1 / 3) * h ∧
        orderPot hm (Function.update y i (y i - h)) ≤ orderPot hm y - (1 / 3) * h) ∧
      (i ≠ descPerm y ⟨0, by omega⟩ →
        orderPot hm (Function.update y i (y i + h)) ≤ orderPot hm y + (2 / 3) * h)) :=
  @BscFeedbackReliability.orderPot_update_le_top2 m hm y i h hh

-- minimizer_grad_structure
example {m : ℕ} (hm : 2 ≤ m) {lam A : ℝ} (hlam : 0 < lam) (hA : 0 < A)
    {x y π : Fin m → ℝ}
    (hy_min : ∀ z : Fin m → ℝ, orderPot hm y + conjK lam A (fun i => x i - y i) ≤
        orderPot hm z + conjK lam A (fun i => x i - z i))
    (hπ : π ∈ simplex m)
    (hπ_eq : conjObj lam A (fun i => x i - y i) π = conjK lam A (fun i => x i - y i))
    (hπ_max : ∀ ν ∈ simplex m, conjObj lam A (fun i => x i - y i) ν ≤
        conjObj lam A (fun i => x i - y i) π) :
    (∀ i : Fin m, π i ≤ 1 / 3) ∨
    (∃ i₀ : Fin m, π i₀ = 1 / 3 ∧ ∀ i : Fin m, i ≠ i₀ → π i ≤ 2 / 3) :=
  @BscFeedbackReliability.minimizer_grad_structure m hm lam A hlam hA x y π hy_min hπ hπ_eq hπ_max

-- exists_greedy_signs_finset
example {m : ℕ} (S : Finset (Fin m)) (w : Fin m → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hw0 : ∀ i ∈ S, 0 ≤ w i) (hwM : ∀ i ∈ S, w i ≤ M) :
    ∃ s : Fin m → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ |∑ i ∈ S, w i * s i| ≤ M :=
  @BscFeedbackReliability.exists_greedy_signs_finset m S w M hM hw0 hwM

-- exists_signs_near_target
example {m : ℕ} (B : Finset (Fin m)) (w : Fin m → ℝ)
    {η : ℝ} (hη : 0 ≤ η) (hw0 : ∀ i ∈ B, 0 ≤ w i) (hwη : ∀ i ∈ B, w i ≤ η)
    (zStar : ℝ) (hz1 : -(∑ i ∈ B, w i) ≤ zStar) (hz2 : zStar ≤ ∑ i ∈ B, w i) :
    ∃ s : Fin m → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ |(∑ i ∈ B, w i * s i) - zStar| ≤ η :=
  @BscFeedbackReliability.exists_signs_near_target m B w η hη hw0 hwη zStar hz1 hz2

-- light_cancel_bound
example {lam D T z η : ℝ} (hlam : 0 < lam) (hD0 : 0 ≤ D) (hTD : D < T) (hT1 : T ≤ 1)
    (hz_abs : |z| ≤ T) (hdist : |z - (-T * (Real.tanh (lam * D / T) / Real.tanh lam))| ≤ η)
    (b : ℝ) (hb : b = 1 ∨ b = -1) :
    b * D + (T / lam) * Real.log (Real.cosh lam + b * (z / T) * Real.sinh lam) ≤
      Real.log (Real.cosh lam) / lam + (Real.exp lam * Real.sinh lam / lam) * η :=
  @BscFeedbackReliability.light_cancel_bound lam D T z η hlam hD0 hTD hT1 hz_abs hdist b hb

-- hybridPot_step_exp_avg
example {m : ℕ} (hm : 2 ≤ m) {lam κ A η : ℝ}
    (hlam : 0 < lam) (hκ_ge : lam ≤ κ) (hA : 0 < A) (hη0 : 0 < η) (hη1 : η < 1 / 3)
    (x : Fin m → ℝ) :
    let K_lam := Real.exp lam * Real.sinh lam / lam
    let eps := 2 / (A * η) + K_lam * η
    ∃ s_b : Fin m → Bool,
      let s : Fin m → ℝ := fun i => if s_b i then 1 else -1
      (Real.exp (κ * hybridPot hm lam A (fun i => x i + s i)) +
       Real.exp (κ * hybridPot hm lam A (fun i => x i - s i))) / 2 ≤
      Real.exp (κ * hybridPot hm lam A x + κ * eps) *
        max (Real.cosh (κ / 3)) ((Real.cosh lam) ^ (κ / lam)) :=
  @BscFeedbackReliability.hybridPot_step_exp_avg m hm lam κ A η hlam hκ_ge hA hη0 hη1 x

-- Main.lean

-- exact_bsc_feedback_reliability
example {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 < R) (hRC : R < bscCapacity p) :
    Filter.Tendsto
      (fun n : ℕ => -(log2 (minAvgErrorProb p n (msgCount n R))) / (n : ℝ))
      Filter.atTop (nhds (tangentBound p R)) :=
  @BscFeedbackReliability.exact_bsc_feedback_reliability p R hp0 hp1 hR0 hRC

-- exact_bsc_feedback_reliability_piecewise
example {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    ∃ aStar : ℝ, 3 < aStar ∧ B_func p aStar = zeroRateExp p ∧
      ∀ R : ℝ, 0 < R → R < bscCapacity p →
        Filter.Tendsto
          (fun n : ℕ => -(log2 (minAvgErrorProb p n (msgCount n R))) / (n : ℝ))
          Filter.atTop
          (nhds (if R ≤ RParam p aStar then zeroRateExp p - (aStar - 1) * R
                 else spherePackingExp p R)) :=
  @BscFeedbackReliability.exact_bsc_feedback_reliability_piecewise p hp0 hp1

-- burnashev_n2_counterexample
example :
    minAvgErrorProb (1 / 9 : ℝ) 2 3 ≤ 43 / 243 ∧
      (43 / 243 : ℝ) < (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 : ℝ) * zeroRateExp (1 / 9 : ℝ)) :=
  @BscFeedbackReliability.burnashev_n2_counterexample

-- ThreeMessage.lean

-- rootBits_consEnc
example {m h : ℕ} (s : Fin m → Bool)
    (fF fT : FeedbackEncoder m h) :
    rootBits (consEnc s fF fT) = s :=
  @BscFeedbackReliability.rootBits_consEnc m h s fF fT

-- tailEnc_consEnc_false
example {m h : ℕ} (s : Fin m → Bool)
    (fF fT : FeedbackEncoder m h) :
    tailEnc (consEnc s fF fT) false = fF :=
  @BscFeedbackReliability.tailEnc_consEnc_false m h s fF fT

-- tailEnc_consEnc_true
example {m h : ℕ} (s : Fin m → Bool)
    (fF fT : FeedbackEncoder m h) :
    tailEnc (consEnc s fF fT) true = fT :=
  @BscFeedbackReliability.tailEnc_consEnc_true m h s fF fT

-- rootBits_permEnc
example {m h : ℕ} (σ : Equiv.Perm (Fin m))
    (enc : FeedbackEncoder m (h + 1)) :
    rootBits (permEnc σ enc) = rootBits enc ∘ σ :=
  @BscFeedbackReliability.rootBits_permEnc m h σ enc

-- tailEnc_permEnc
example {m h : ℕ} (σ : Equiv.Perm (Fin m))
    (enc : FeedbackEncoder m (h + 1)) (b : Bool) :
    tailEnc (permEnc σ enc) b = permEnc σ (tailEnc enc b) :=
  @BscFeedbackReliability.tailEnc_permEnc m h σ enc b

def baseline_finConsBoolEquiv (h : ℕ) : (Fin (h + 1) → Bool) ≃ Bool × (Fin h → Bool) where
  toFun y := (y ⟨0, Nat.zero_lt_succ h⟩, Fin.tail y)
  invFun p := Fin.cons p.1 p.2
  left_inv y := Fin.cons_self_tail y
  right_inv p := by
    ext
    · simp [Fin.cons_zero]
    · simp [Fin.tail_cons]

example : @finConsBoolEquiv = @baseline_finConsBoolEquiv := rfl

-- sum_fin_cons_bool
example {h : ℕ} (F : (Fin (h + 1) → Bool) → ℝ) :
    ∑ y : Fin (h + 1) → Bool, F y =
      ∑ y_t : Fin h → Bool, (F (Fin.cons false y_t) + F (Fin.cons true y_t)) :=
  @BscFeedbackReliability.sum_fin_cons_bool h F

-- prefixOf_cons_zero
example {h : ℕ} (b : Bool) (y_t : Fin h → Bool) :
    prefixOf (Fin.cons b y_t) (0 : Fin (h + 1)) = Fin.elim0 :=
  @BscFeedbackReliability.prefixOf_cons_zero h b y_t

-- prefixOf_cons_succ
example {h : ℕ} (b : Bool) (y_t : Fin h → Bool) (j : Fin h) :
    prefixOf (Fin.cons b y_t) j.succ = Fin.cons (α := fun _ => Bool) b (prefixOf y_t j) :=
  @BscFeedbackReliability.prefixOf_cons_succ h b y_t j

-- mismatchCount_cons
example {m h : ℕ} (enc : FeedbackEncoder m (h + 1)) (i : Fin m)
    (b : Bool) (y_t : Fin h → Bool) :
    mismatchCount enc i (Fin.cons b y_t) =
      (if rootBits enc i = b then 0 else 1) + mismatchCount (tailEnc enc b) i y_t :=
  @BscFeedbackReliability.mismatchCount_cons m h enc i b y_t

-- max3_perm
example (a b c : ℝ) :
    max3 a b c = max3 a c b ∧ max3 a b c = max3 b a c ∧ max3 a b c = max3 c b a :=
  @BscFeedbackReliability.max3_perm a b c

-- fin3_cases
example (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 :=
  @BscFeedbackReliability.fin3_cases x

-- max3_comp_perm
example (f : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) :
    max3 (f (σ 0)) (f (σ 1)) (f (σ 2)) = max3 (f 0) (f 1) (f 2) :=
  @BscFeedbackReliability.max3_comp_perm f σ

-- leafMaxSum_eq_sum
example (r : ℝ) : ∀ (h : ℕ) (d : Fin 3 → ℕ) (enc : FeedbackEncoder 3 h),
    leafMaxSum r h d enc =
      ∑ y : Fin h → Bool,
        max3 (r ^ (d 0 + mismatchCount enc 0 y))
             (r ^ (d 1 + mismatchCount enc 1 y))
             (r ^ (d 2 + mismatchCount enc 2 y)) :=
  @BscFeedbackReliability.leafMaxSum_eq_sum r

-- leafMaxSum_perm
example (r : ℝ) : ∀ (h : ℕ) (d : Fin 3 → ℕ) (enc : FeedbackEncoder 3 h)
    (σ : Equiv.Perm (Fin 3)),
    leafMaxSum r h (d ∘ σ) (permEnc σ enc) = leafMaxSum r h d enc :=
  @BscFeedbackReliability.leafMaxSum_perm r

-- leafMaxSum_flip_root
example (r : ℝ) (h : ℕ) (d : Fin 3 → ℕ) (s : Fin 3 → Bool)
    (fF fT : FeedbackEncoder 3 h) :
    leafMaxSum r (h + 1) d (consEnc (fun i => !(s i)) fT fF) =
      leafMaxSum r (h + 1) d (consEnc s fF fT) :=
  @BscFeedbackReliability.leafMaxSum_flip_root r h d s fF fT

-- minIdx3_le
example (d : Fin 3 → ℕ) (j : Fin 3) : d (minIdx3 d) ≤ d j :=
  @BscFeedbackReliability.minIdx3_le d j

-- leafMaxSum_greedyEnc
example (r : ℝ) : ∀ (h : ℕ) (d : Fin 3 → ℕ),
    leafMaxSum r h d (greedyEnc h d) = optVal r h d :=
  @BscFeedbackReliability.leafMaxSum_greedyEnc r

-- greedy_step_one
example {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (d : Fin 3 → ℕ)
    (s : Fin 3 → Bool) :
    max3 (r ^ stepCount d s false 0) (r ^ stepCount d s false 1) (r ^ stepCount d s false 2) +
    max3 (r ^ stepCount d s true 0) (r ^ stepCount d s true 1) (r ^ stepCount d s true 2) ≤
      optVal r 1 d :=
  @BscFeedbackReliability.greedy_step_one r hr0 hr1 d s

-- exists_min_iso_of_not_stay
example (d : Fin 3 → ℕ) (s : Fin 3 → Bool) (idx : Fin 3)
    (hi₀ : ∀ j, d idx ≤ d j)
    (hnot : ¬((∀ j, d idx + (if s idx = false then 0 else 1) ≤
        d j + (if s j = false then 0 else 1)) ∧
              (∀ j, d idx + (if s idx = true then 0 else 1) ≤
                  d j + (if s j = true then 0 else 1)))) :
    ∃ j₀ : Fin 3, (∀ j, d j₀ ≤ d j) ∧ (s = isoBit j₀ ∨ s = fun i => !(isoBit j₀ i)) :=
  @BscFeedbackReliability.exists_min_iso_of_not_stay d s idx hi₀ hnot

-- three_msg_greedy_optimal
example {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∀ (h : ℕ) (d : Fin 3 → ℕ) (enc : FeedbackEncoder 3 h),
      leafMaxSum r h d enc ≤ optVal r h d :=
  @BscFeedbackReliability.three_msg_greedy_optimal r hr0 hr1

-- sum_eq_sorted_three
example (d : Fin 3 → ℕ) :
    d 0 + d 1 + d 2 = min3Nat d + mid3Nat d + max3Nat d :=
  @BscFeedbackReliability.sum_eq_sorted_three d

-- min3Nat_le_mid3Nat
example (d : Fin 3 → ℕ) : min3Nat d ≤ mid3Nat d :=
  @BscFeedbackReliability.min3Nat_le_mid3Nat d

-- mid3Nat_le_max3Nat
example (d : Fin 3 → ℕ) : mid3Nat d ≤ max3Nat d :=
  @BscFeedbackReliability.mid3Nat_le_max3Nat d

-- greedy_step_sum_false
example (d : Fin 3 → ℕ) :
    let d' := stepCount d (isoBit (minIdx3 d)) false
    d' 0 + d' 1 + d' 2 = d 0 + d 1 + d 2 + 1 :=
  @BscFeedbackReliability.greedy_step_sum_false d

-- greedy_step_sum_true
example (d : Fin 3 → ℕ) :
    let d' := stepCount d (isoBit (minIdx3 d)) true
    d' 0 + d' 1 + d' 2 = d 0 + d 1 + d 2 + 2 :=
  @BscFeedbackReliability.greedy_step_sum_true d

-- greedy_step_gapZ_false
example (d : Fin 3 → ℕ) :
    let d' := stepCount d (isoBit (minIdx3 d)) false
    (gapZ d = 0 → gapZ d' ≤ 1) ∧ (0 < gapZ d → gapZ d' = gapZ d - 1) :=
  @BscFeedbackReliability.greedy_step_gapZ_false d

-- greedy_step_gapZ_true
example (d : Fin 3 → ℕ) :
    let d' := stepCount d (isoBit (minIdx3 d)) true
    (gapZ d = 0 → gapZ d' ≤ 1) ∧ (0 < gapZ d → gapZ d' = gapZ d + 1) :=
  @BscFeedbackReliability.greedy_step_gapZ_true d

-- tiltedExp_const
example (κ : ℝ) (c : ℝ) : ∀ (h : ℕ) (d : Fin 3 → ℕ),
    tiltedExp κ h d (fun _ => c) = c :=
  @BscFeedbackReliability.tiltedExp_const κ c

-- tiltedExp_mono
example (κ : ℝ) {f g : (Fin 3 → ℕ) → ℝ} (hfg : ∀ d, f d ≤ g d) :
    ∀ (h : ℕ) (d : Fin 3 → ℕ), tiltedExp κ h d f ≤ tiltedExp κ h d g :=
  @BscFeedbackReliability.tiltedExp_mono κ f g hfg

-- tiltedExp_add
example (κ : ℝ) (f g : (Fin 3 → ℕ) → ℝ) :
    ∀ (h : ℕ) (d : Fin 3 → ℕ),
      tiltedExp κ h d (fun x => f x + g x) = tiltedExp κ h d f + tiltedExp κ h d g :=
  @BscFeedbackReliability.tiltedExp_add κ f g

-- tiltedExp_mul_const
example (κ : ℝ) (c : ℝ) (f : (Fin 3 → ℕ) → ℝ) :
    ∀ (h : ℕ) (d : Fin 3 → ℕ),
      tiltedExp κ h d (fun x => c * f x) = c * tiltedExp κ h d f :=
  @BscFeedbackReliability.tiltedExp_mul_const κ c f

-- tiltedExp_sq_mul_le
example (κ : ℝ) (f g : (Fin 3 → ℕ) → ℝ) :
    ∀ (h : ℕ) (d : Fin 3 → ℕ),
      (tiltedExp κ h d (fun x => f x * g x)) ^ 2 ≤
        tiltedExp κ h d (fun x => (f x) ^ 2) * tiltedExp κ h d (fun x => (g x) ^ 2) :=
  @BscFeedbackReliability.tiltedExp_sq_mul_le κ f g

-- tiltedExp_inv_sq_ge
example (κ : ℝ) {X : (Fin 3 → ℕ) → ℝ} (hX : ∀ d, 0 < X d)
    (h : ℕ) (d : Fin 3 → ℕ) :
    (tiltedExp κ h d X)⁻¹ ^ 2 ≤ tiltedExp κ h d (fun x => (X x)⁻¹ ^ 2) :=
  @BscFeedbackReliability.tiltedExp_inv_sq_ge κ X hX h d

-- tiltedExp_gapZ_drift
example {κ : ℝ} (hκ : 0 < κ) :
    let w := Real.exp (κ / 3)
    let γ := (Real.cosh (κ / 3))⁻¹
    ∀ (h : ℕ) (d : Fin 3 → ℕ),
      tiltedExp κ h d (fun x => w ^ gapZ x) ≤
        γ ^ h * w ^ gapZ d + w * (1 - γ ^ h) / (1 - γ) :=
  @BscFeedbackReliability.tiltedExp_gapZ_drift κ hκ

-- greedy_uniform_to_tilted
example (κ : ℝ) :
    ∀ (h : ℕ) (d : Fin 3 → ℕ) (f : (Fin 3 → ℕ) → ℝ),
      (∑ y : Fin h → Bool,
        f (fun i => d i + mismatchCount (greedyEnc h d) i y)) =
      (2 * Real.cosh (κ / 3)) ^ h *
        tiltedExp κ h d (fun d' =>
          Real.exp (-κ * ((h : ℝ) - (2 / 3) * (((d' 0 + d' 1 + d' 2 : ℕ) : ℝ) -
            ((d 0 + d 1 + d 2 : ℕ) : ℝ)))) * f d') :=
  @BscFeedbackReliability.greedy_uniform_to_tilted κ

-- threeMsgConst_pos
example {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    0 < threeMsgConst p :=
  @BscFeedbackReliability.threeMsgConst_pos p hp0 hp1

-- avgErrorProb_three_eq
example {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (h : ℕ) (enc : FeedbackEncoder 3 h) :
    avgErrorProb p enc (mlDecoder (by norm_num) enc) =
      1 - ((1 - p) ^ h / 3) * leafMaxSum (p / (1 - p)) h (fun _ => 0) enc :=
  @BscFeedbackReliability.avgErrorProb_three_eq p hp0 hp1 h enc

-- three_msg_lower_bound
example {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (h : ℕ) :
    threeMsgConst p * (2 : ℝ) ^ (-(h : ℝ) * zeroRateExp p) ≤ minAvgErrorProb p h 3 :=
  @BscFeedbackReliability.three_msg_lower_bound p hp0 hp1 h

end BscFeedbackReliability
