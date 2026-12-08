module

public import GeneticTakeoverProof.Defs

/-!
# Abortion at a mismatch (development file)

Mismatches form a Poisson stream of intensity `c` along a copy, each aborting it with probability
`α`; `β = cα`. In units of the copy time the master rate `x_M` solves `Φ(β, x_M) = -c` and the
junk rate `x_U` (before the slowdown `σ`) solves `Φ(β, x_U) = -β`.
-/

@[expose] public section

open Real Set Filter Topology

namespace GeneticTakeoverProof

open GeneticTakeover

/-- The secant slope of `exp` from `0` is strictly increasing. -/
lemma slope_exp_lt {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x < y) :
    (exp x - 1) / x < (exp y - 1) / y := by
  have h := strictConvexOn_exp.secant_strict_mono (a := 0) (x := x) (y := y) (mem_univ _)
    (mem_univ _) (mem_univ _) hx hy hxy
  simpa using h

lemma slope_exp_pos {z : ℝ} (hz : 0 < z) : 0 < (exp z - 1) / z :=
  div_pos (by linarith [add_one_lt_exp hz.ne']) hz

/-- `Φ(β, x) = log x + log((e^{β+x} - 1)/(β+x)) - β`. -/
lemma Phi_eq {β x : ℝ} (hβ : 0 ≤ β) (hx : 0 < x) :
    Phi β x = log x + log ((exp (β + x) - 1) / (β + x)) - β := by
  have hz : 0 < β + x := by linarith
  have he : 0 < exp (β + x) - 1 := by linarith [add_one_lt_exp hz.ne']
  have h1 : 1 - exp (-(β + x)) = (exp (β + x) - 1) * exp (-(β + x)) := by
    rw [sub_mul, ← exp_add]; simp
  unfold Phi
  rw [h1, log_mul he.ne' (exp_pos _).ne', log_exp, log_div he.ne' hz.ne']
  ring

/-- `Φ(β, x) = log x + x + log((e^{-(β+x)} - 1)/(-(β+x)))`. -/
lemma Phi_eq' {β x : ℝ} (hβ : 0 ≤ β) (hx : 0 < x) :
    Phi β x = log x + x + log ((exp (-(β + x)) - 1) / (-(β + x))) := by
  have hz : 0 < β + x := by linarith
  have h1 : (exp (-(β + x)) - 1) / (-(β + x)) = (1 - exp (-(β + x))) / (β + x) := by
    rw [div_neg, ← neg_div, neg_sub]
  have he : 0 < 1 - exp (-(β + x)) := by
    exact sub_pos.2 ((Real.exp_lt_exp.2 (by linarith : -(β + x) < 0)).trans_eq Real.exp_zero)
  unfold Phi
  rw [h1, log_div he.ne' hz.ne']
  ring

/-- `Φ` is strictly increasing in `x`. -/
lemma Phi_lt_Phi_of_lt {β x₁ x₂ : ℝ} (hβ : 0 ≤ β) (hx₁ : 0 < x₁) (h : x₁ < x₂) :
    Phi β x₁ < Phi β x₂ := by
  rw [Phi_eq hβ hx₁, Phi_eq hβ (hx₁.trans h)]
  have h1 : log x₁ < log x₂ := log_lt_log hx₁ h
  have h2 : log ((exp (β + x₁) - 1) / (β + x₁)) < log ((exp (β + x₂) - 1) / (β + x₂)) :=
    log_lt_log (slope_exp_pos (by linarith))
      (slope_exp_lt (by linarith) (by linarith) (by linarith))
  linarith

/-- `Φ` is strictly decreasing in `β`. -/
lemma Phi_lt_Phi_of_beta_lt {β₁ β₂ x : ℝ} (hβ₁ : 0 ≤ β₁) (h : β₁ < β₂) (hx : 0 < x) :
    Phi β₂ x < Phi β₁ x := by
  rw [Phi_eq' hβ₁ hx, Phi_eq' (hβ₁.trans h.le) hx]
  have he2 : exp (-(β₂ + x)) < 1 :=
    (Real.exp_lt_exp.2 (by linarith : -(β₂ + x) < 0)).trans_eq Real.exp_zero
  have hpos : 0 < (exp (-(β₂ + x)) - 1) / (-(β₂ + x)) := by
    rw [div_neg, ← neg_div, neg_sub]
    exact div_pos (by linarith) (by linarith)
  have := log_lt_log hpos (slope_exp_lt (x := -(β₂ + x)) (y := -(β₁ + x)) (by linarith)
    (by linarith) (by linarith))
  linarith

/-- `Φ(β, x) + β` is strictly increasing in `β`. -/
lemma Phi_add_lt {β₁ β₂ x : ℝ} (hβ₁ : 0 ≤ β₁) (h : β₁ < β₂) (hx : 0 < x) :
    Phi β₁ x + β₁ < Phi β₂ x + β₂ := by
  rw [Phi_eq hβ₁ hx, Phi_eq (hβ₁.trans h.le) hx]
  have := log_lt_log (slope_exp_pos (z := β₁ + x) (by linarith))
    (slope_exp_lt (x := β₁ + x) (y := β₂ + x) (by linarith) (by linarith) (by linarith))
  linarith

/-- Each rate equation has exactly one positive root. -/
theorem Phi_existsUnique {β : ℝ} (hβ : 0 ≤ β) (t : ℝ) : ∃! x, 0 < x ∧ Phi β x = t := by
  have hE1 : ∀ z, 0 < z → 1 ≤ (exp z - 1) / z := fun z hz => by
    rw [le_div_iff₀ hz]; linarith [add_one_le_exp z]
  set B := log ((exp (β + 1) - 1) / (β + 1)) with hB
  -- a point where `Φ < t` and a point where `Φ > t`
  set a := min (1 / 2) (exp (t - B + β - 1)) with ha
  have ha0 : 0 < a := lt_min (by norm_num) (exp_pos _)
  have ha1 : a ≤ 1 / 2 := min_le_left _ _
  have hlow : Phi β a < t := by
    rw [Phi_eq hβ ha0]
    have h1 : log a ≤ t - B + β - 1 := by
      rw [← log_exp (t - B + β - 1)]; exact log_le_log ha0 (min_le_right _ _)
    have h2 : log ((exp (β + a) - 1) / (β + a)) ≤ B :=
      log_le_log (slope_exp_pos (by linarith)) (by
        rcases eq_or_lt_of_le (show β + a ≤ β + 1 by linarith) with h | h
        · rw [h]
        · exact (slope_exp_lt (by linarith) (by linarith) h).le)
    linarith
  set b := exp (t + β + 1) with hb
  have hb0 : 0 < b := exp_pos _
  have hhigh : t < Phi β b := by
    rw [Phi_eq hβ hb0, hb, log_exp]
    have := log_nonneg (hE1 (β + exp (t + β + 1)) (by positivity))
    linarith
  have hab : a < b := by
    by_contra hc
    have := (show b ≤ a from le_of_not_gt hc)
    rcases eq_or_lt_of_le this with h | h
    · rw [h] at hhigh; linarith
    · linarith [Phi_lt_Phi_of_lt hβ hb0 h]
  have hcont : ContinuousOn (Phi β) (Icc a b) := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le ha0 hx.1
    have hz : 0 < β + x := by linarith
    have he : 0 < 1 - exp (-(β + x)) := by exact sub_pos.2 ((Real.exp_lt_exp.2 (by linarith : -(β + x) < 0)).trans_eq Real.exp_zero)
    apply ContinuousAt.continuousWithinAt
    unfold Phi
    apply ContinuousAt.sub
    · apply ContinuousAt.add
      · exact (continuousAt_log hx0.ne').add continuousAt_id
      · exact ContinuousAt.log (by fun_prop) he.ne'
    · exact ContinuousAt.log (by fun_prop) hz.ne'
  obtain ⟨x, hx, hxt⟩ := intermediate_value_Icc hab.le hcont ⟨hlow.le, hhigh.le⟩
  refine ⟨x, ⟨lt_of_lt_of_le ha0 hx.1, hxt⟩, fun y ⟨hy0, hyt⟩ => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le ha0 hx.1
  rcases lt_trichotomy y x with h | h | h
  · linarith [Phi_lt_Phi_of_lt hβ hy0 h]
  · exact h
  · linarith [Phi_lt_Phi_of_lt hβ hx0 h]

/-- Theorem (abortion, i): the master rate is strictly increasing in the abortion probability. -/
theorem xM_lt_of_lt {c α₁ α₂ x₁ x₂ : ℝ} (hc : 0 < c) (hα₁ : 0 ≤ α₁) (h : α₁ < α₂)
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (h₁ : Phi (c * α₁) x₁ = -c) (h₂ : Phi (c * α₂) x₂ = -c) :
    x₁ < x₂ := by
  by_contra hcon
  have hle : x₂ ≤ x₁ := le_of_not_gt hcon
  have hβ : c * α₁ < c * α₂ := mul_lt_mul_of_pos_left h hc
  have h1 : Phi (c * α₂) x₁ < Phi (c * α₁) x₁ :=
    Phi_lt_Phi_of_beta_lt (mul_nonneg hc.le hα₁) hβ hx₁
  rcases eq_or_lt_of_le hle with he | hlt
  · rw [he] at h₂; linarith
  · have := Phi_lt_Phi_of_lt (mul_nonneg hc.le (hα₁.trans h.le)) hx₂ hlt; linarith

/-- Theorem (abortion, i): the junk rate is strictly decreasing in the abortion probability. -/
theorem xU_lt_of_lt {c α₁ α₂ x₁ x₂ : ℝ} (hc : 0 < c) (hα₁ : 0 ≤ α₁) (h : α₁ < α₂)
    (hx₁ : 0 < x₁) (h₁ : Phi (c * α₁) x₁ = -(c * α₁))
    (h₂ : Phi (c * α₂) x₂ = -(c * α₂)) : x₂ < x₁ := by
  by_contra hcon
  have hle : x₁ ≤ x₂ := le_of_not_gt hcon
  have hβ : c * α₁ < c * α₂ := mul_lt_mul_of_pos_left h hc
  have h1 := Phi_add_lt (mul_nonneg hc.le hα₁) hβ hx₁
  rcases eq_or_lt_of_le hle with he | hlt
  · rw [he] at h1 h₁; linarith
  · have := Phi_lt_Phi_of_lt (mul_nonneg hc.le (hα₁.trans h.le)) hx₁ hlt; linarith

/-- Theorem (abortion, ii): at `α = 1` master and junk solve the same equation, and the master is
faster than without abortion: `x_M > log(1 + e^{-c})`. -/
theorem abortion_full {c xM xU : ℝ} (hc : 0 < c) (hxM : 0 < xM) (hxU : 0 < xU)
    (hM : Phi (c * 1) xM = -c) (hU : Phi (c * 1) xU = -(c * 1)) :
    xM = xU ∧ log (1 + exp (-c)) < xM := by
  rw [mul_one] at hM hU
  refine ⟨?_, ?_⟩
  · rcases lt_trichotomy xM xU with h | h | h
    · linarith [Phi_lt_Phi_of_lt hc.le hxM h]
    · exact h
    · linarith [Phi_lt_Phi_of_lt hc.le hxU h]
  · set u := exp (-c) with hu
    have hu0 : 0 < u := exp_pos _
    have hu1 : u < 1 := (Real.exp_lt_exp.2 (by linarith : -c < 0)).trans_eq Real.exp_zero
    set x0 := log (1 + u) with hx0
    have hx00 : 0 < x0 := log_pos (by linarith)
    have hx0u : x0 ≤ u := by
      have := log_le_sub_one_of_pos (show 0 < 1 + u by linarith); linarith
    have hlt : Phi c x0 < -c := by
      rw [Phi_eq hc.le hx00]
      have hez : exp (c + x0) - 1 = exp c := by
        rw [exp_add, hx0, exp_log (by linarith), hu, mul_add, mul_one, ← exp_add]; simp
      rw [hez, log_div (exp_pos c).ne' (by linarith), log_exp]
      have hc1 : 1 - u < c := by
        have := add_one_lt_exp (show -c ≠ 0 by linarith); rw [← hu] at this; linarith
      -- `x0 / (c + x0) < e^{-c}`
      have key : x0 < u * (c + x0) := by nlinarith
      have : log x0 - log (c + x0) < -c := by
        rw [← log_div hx00.ne' (by linarith), ← log_exp (-c), ← hu]
        apply log_lt_log (by positivity)
        rw [div_lt_iff₀ (by linarith)]; linarith
      linarith
    by_contra hcon
    have hle : xM ≤ x0 := le_of_not_gt hcon
    rcases eq_or_lt_of_le hle with he | hl
    · rw [he] at hM; linarith
    · linarith [Phi_lt_Phi_of_lt hc.le hxM hl]

/-- Theorem (abortion, iii): with neutral mutants (`σ = 1`) junk is faster than the master at
every abortion probability below one. -/
theorem junk_wins_neutral {c α xM xU : ℝ} (hc : 0 < c) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hxU : 0 < xU) (hM : Phi (c * α) xM = -c) (hU : Phi (c * α) xU = -(c * α)) :
    xM < xU := by
  have hβ : 0 ≤ c * α := mul_nonneg hc.le hα0
  have hlt : c * α < c := by nlinarith
  by_contra hcon
  have hle : xU ≤ xM := le_of_not_gt hcon
  rcases eq_or_lt_of_le hle with he | hl
  · rw [he] at hU; linarith
  · linarith [Phi_lt_Phi_of_lt hβ hxU hl]

/-- Theorem (abortion, iii): for `σ > 1` the master beats junk at `α = 1`, and the set of abortion
probabilities at which it does so is closed upwards, so it is `(α^*, 1]` or `[α^*, 1]`. -/
theorem master_beats_junk_upward {c σ α₁ α₂ x₁ x₂ y₁ y₂ : ℝ} (hc : 0 < c) (hσ : 0 < σ)
    (hα₁ : 0 ≤ α₁) (h : α₁ < α₂) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hy₁ : 0 < y₁)
    (hM₁ : Phi (c * α₁) x₁ = -c) (hM₂ : Phi (c * α₂) x₂ = -c)
    (hU₁ : Phi (c * α₁) y₁ = -(c * α₁)) (hU₂ : Phi (c * α₂) y₂ = -(c * α₂))
    (hwin : y₁ / σ < x₁) : y₂ / σ < x₂ := by
  have h1 := xM_lt_of_lt hc hα₁ h hx₁ hx₂ hM₁ hM₂
  have h2 := xU_lt_of_lt hc hα₁ h hy₁ hU₁ hU₂
  have : y₂ / σ < y₁ / σ := div_lt_div_of_pos_right h2 hσ
  linarith

theorem master_beats_junk_full {c σ xM xU : ℝ} (hc : 0 < c) (hσ : 1 < σ) (hxM : 0 < xM)
    (hxU : 0 < xU) (hM : Phi (c * 1) xM = -c) (hU : Phi (c * 1) xU = -(c * 1)) : xU / σ < xM := by
  rw [← (abortion_full hc hxM hxU hM hU).1, div_lt_iff₀ (by linarith)]
  nlinarith

/-- Theorem (abortion, v): clustered mismatches abort at least as often as single ones:
`α_eff = 1 - E(1-α)^m ≥ α` for any cluster-size law on `m ≥ 1`. -/
theorem alpha_eff_ge {s : Finset ℕ} {w : ℕ → ℝ} (hw : ∀ m ∈ s, 0 ≤ w m) (hsum : ∑ m ∈ s, w m = 1)
    (hm : ∀ m ∈ s, 1 ≤ m) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    α ≤ 1 - ∑ m ∈ s, w m * (1 - α) ^ m := by
  have : ∑ m ∈ s, w m * (1 - α) ^ m ≤ ∑ m ∈ s, w m * (1 - α) := by
    apply Finset.sum_le_sum
    intro m hms
    apply mul_le_mul_of_nonneg_left _ (hw m hms)
    calc (1 - α) ^ m ≤ (1 - α) ^ 1 :=
          pow_le_pow_of_le_one (by linarith) (by linarith) (hm m hms)
      _ = 1 - α := pow_one _
  rw [← Finset.sum_mul, hsum, one_mul] at this
  linarith

end GeneticTakeoverProof
