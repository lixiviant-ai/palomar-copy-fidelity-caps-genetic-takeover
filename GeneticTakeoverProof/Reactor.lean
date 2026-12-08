module

public import GeneticTakeoverProof.Defs

/-!
# Reactor rates, error thresholds, the quasispecies share and paired copies (development file)

Long-template Euler–Lotka rates in units of the compartment period: compartments `log 2`,
masters `ν log(1+q)`, junk `ν log 2 / σ`.
-/

@[expose] public section

open Real Filter Topology Finset Set

namespace GeneticTakeoverProof

open GeneticTakeover

/-! ### Rates and the phase diagram -/

lemma log_two_pos' : 0 < log (2 : ℝ) := log_pos (by norm_num)

/-- `a log(1+q) < log 2 ⇔ q < 2^{1/a} - 1`. -/
lemma mul_log_lt_log_two_iff {a q : ℝ} (ha : 0 < a) (hq : 0 ≤ q) :
    a * log (1 + q) < log 2 ↔ q < (2 : ℝ) ^ (1 / a) - 1 := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (1 / a) := rpow_pos_of_pos (by norm_num) _
  rw [show q < (2 : ℝ) ^ (1 / a) - 1 ↔ 1 + q < (2 : ℝ) ^ (1 / a) by
    constructor <;> intro h <;> linarith, ← log_lt_log_iff (by linarith) h2,
    log_rpow (by norm_num), one_div_mul_eq_div, lt_div_iff₀ ha]
  constructor <;> intro h <;> linarith [mul_comm a (log (1 + q))]

lemma rateM_lt_rateU_iff {ν σ q : ℝ} (hν : 0 < ν) (hσ : 0 < σ) (hq : 0 ≤ q) :
    rateM ν q < rateU ν σ ↔ q < (2 : ℝ) ^ (1 / σ) - 1 := by
  unfold rateM rateU
  rw [← mul_log_lt_log_two_iff hσ hq, lt_div_iff₀ hσ]
  constructor <;> intro h <;> nlinarith

/-- Theorem (junk takeover, i): junk has the strictly largest rate iff `ν > σ` and
`q < 2^{1/σ} - 1`. -/
theorem junk_top_iff {ν σ q : ℝ} (hν : 0 < ν) (hσ : 0 < σ) (hq : 0 ≤ q) :
    (rateC < rateU ν σ ∧ rateM ν q < rateU ν σ) ↔ (σ < ν ∧ q < (2 : ℝ) ^ (1 / σ) - 1) := by
  rw [rateM_lt_rateU_iff hν hσ hq]
  unfold rateC rateU
  have hl := log_two_pos'
  have e1 : log 2 < ν * log 2 / σ ↔ σ < ν := by
    rw [lt_div_iff₀ hσ]; constructor <;> intro h <;> nlinarith
  rw [e1]

/-- Theorem (junk takeover, iii): mutants no slower than the master make junk outgrow the master
at every fidelity below one. -/
theorem junk_beats_master_of_neutral {ν σ q : ℝ} (hν : 0 < ν) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q < 1) : rateM ν q < rateU ν σ := by
  unfold rateM rateU
  have hlt : log (1 + q) < log 2 := log_lt_log (by linarith) (by linarith)
  have hl := log_two_pos'
  have hge : log 2 ≤ log 2 / σ := by rw [le_div_iff₀ hσ0]; nlinarith
  calc ν * log (1 + q) < ν * log 2 := mul_lt_mul_of_pos_left hlt hν
    _ ≤ ν * (log 2 / σ) := mul_le_mul_of_nonneg_left hge hν.le
    _ = ν * log 2 / σ := by ring

/-- Theorem (junk takeover, iv): if `ν/σ < 1 < ν` and `q < 2^{1/ν} - 1`, compartments have the
strictly largest rate. -/
theorem compartments_clear {ν σ q : ℝ} (hσ : 0 < σ) (hνσ : ν / σ < 1) (hν : 1 < ν) (hq0 : 0 ≤ q)
    (hq : q < (2 : ℝ) ^ (1 / ν) - 1) : rateM ν q < rateC ∧ rateU ν σ < rateC := by
  refine ⟨(mul_log_lt_log_two_iff (by linarith) hq0).2 hq, ?_⟩
  unfold rateU rateC
  have hl := log_two_pos'
  rw [div_lt_one hσ] at hνσ
  rw [div_lt_iff₀ hσ]; nlinarith

/-! ### Seeding a compositional reactor -/

/-- `extinct θ` is a fixed point of the geometric offspring law. -/
lemma extinct_root {θ : ℝ} (hθ : 0 < θ) : θ * extinct θ ^ 2 - extinct θ + (1 - θ) = 0 := by
  unfold extinct
  rcases le_total 1 ((1 - θ) / θ) with h | h
  · rw [min_eq_left h]; ring
  · rw [min_eq_right h]; field_simp; ring

/-- Theorem (junk takeover, ii): if `σ < ν`, junk lineages survive with positive probability
and the master's extinction equation has a root in `(0, 1)`, so a single master triggers junk
takeover with positive probability, whatever its own fidelity. -/
theorem seeding {ν σ q : ℝ} (hν : 0 < ν) (hσ : 0 < σ) (hσν : σ < ν) (hq1 : q < 1) :
    extinct (thetaU ν σ) < 1 ∧
      ∃ e ∈ Ioo (0 : ℝ) 1, seedQuad (thetaM ν) q (extinct (thetaU ν σ)) e = 0 := by
  have hU : 1 / 2 < thetaU ν σ := by
    unfold thetaU
    have e : (1 : ℝ) / 2 = (2 : ℝ) ^ (-(1 : ℝ)) := by rw [rpow_neg_one]; norm_num
    rw [e, rpow_lt_rpow_left_iff (by norm_num), neg_lt_neg_iff, div_lt_one hν]; exact hσν
  have heU : extinct (thetaU ν σ) < 1 := by
    unfold extinct
    rw [min_lt_iff]; right
    rw [div_lt_one (by linarith)]; linarith
  have heU0 : 0 ≤ extinct (thetaU ν σ) := by
    unfold extinct
    exact le_min zero_le_one (div_nonneg (by
      have : thetaU ν σ ≤ 1 := by
        unfold thetaU; exact rpow_le_one_of_one_le_of_nonpos (by norm_num)
          (by have := div_pos hσ hν; linarith)
      linarith) (by linarith))
  have hM0 : 0 < thetaM ν := rpow_pos_of_pos (by norm_num) _
  have hM1 : thetaM ν < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (by have := div_pos one_pos hν; linarith)
  refine ⟨heU, ?_⟩
  set f := fun e => seedQuad (thetaM ν) q (extinct (thetaU ν σ)) e with hf
  have hcont : ContinuousOn f (Icc 0 1) := by
    apply Continuous.continuousOn; simp only [hf, seedQuad]; fun_prop
  have h0 : 0 < f 0 := by simp only [hf, seedQuad]; norm_num; linarith
  have h1 : f 1 < 0 := by
    simp only [hf, seedQuad]
    have : 0 < thetaM ν * (1 - q) * (1 - extinct (thetaU ν σ)) :=
      mul_pos (mul_pos hM0 (by linarith)) (by linarith)
    nlinarith
  obtain ⟨e, he, hfe⟩ := intermediate_value_Ioo' zero_le_one hcont ⟨h1, h0⟩
  exact ⟨e, he, hfe⟩

/-! ### The finite-length error threshold -/

/-- `(1 + c (b^{1/k} - 1))^k → b^c` as `k → ∞`. -/
lemma tendsto_pow_one_add_rpow {b c : ℝ} (hb : 1 ≤ b) (hc : 0 ≤ c) :
    Tendsto (fun k : ℕ => (1 + c * (b ^ (1 / (k : ℝ)) - 1)) ^ k) atTop (𝓝 (b ^ c)) := by
  set L := log b
  set f : ℝ → ℝ := fun h => log (1 + c * (exp (h * L) - 1)) with hf
  have h1 : HasDerivAt (fun h => exp (h * L)) L 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const L).exp
  have h2 : HasDerivAt (fun h => 1 + c * (exp (h * L) - 1)) (c * L) 0 := by
    simpa using ((h1.sub_const 1).const_mul c).const_add 1
  have hfd : HasDerivAt f (c * L) 0 := by
    have h3 := h2.log (by simp)
    simpa [hf] using h3
  have hslope := hasDerivAt_iff_tendsto_slope_zero.1 hfd
  have hk : Tendsto (fun k : ℕ => (1 / (k : ℝ))) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_atTop_nhds_zero_nat, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with k hk
    simp only [mem_compl_iff, mem_singleton_iff, one_div, inv_eq_zero, Nat.cast_eq_zero]
    omega
  have hexp := (continuous_exp.tendsto _).comp (hslope.comp hk)
  have e1 : exp (c * L) = b ^ c := by rw [rpow_def_of_pos (by linarith), mul_comm]
  rw [e1] at hexp
  refine hexp.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hf0 : f 0 = 0 := by simp [hf]
  have hbk : b ^ ((k : ℝ)⁻¹) = exp ((k : ℝ)⁻¹ * L) := by
    rw [rpow_def_of_pos (by linarith), mul_comm]
  have hpos : 0 < 1 + c * (exp ((k : ℝ)⁻¹ * L) - 1) := by
    have : 1 ≤ exp ((k : ℝ)⁻¹ * L) := one_le_exp (mul_nonneg (by positivity) (log_nonneg hb))
    nlinarith
  simp only [Function.comp, smul_eq_mul, hf0, sub_zero, zero_add, one_div, inv_inv]
  rw [hbk, hf]
  simp only
  rw [exp_nat_mul, exp_log hpos]

/-- At `k = 1` the threshold is Eigen's `1/σ`. -/
theorem qcat_one (σ : ℝ) : qcat σ 1 = 1 / σ := by
  unfold qcat; norm_num

/-- For `σ ≥ 1` the finite-length threshold is never below the long-template threshold. -/
theorem qcat_ge_long {σ : ℝ} (k : ℕ) (hσ : 1 ≤ σ) (hk : 1 ≤ k) :
    (2 : ℝ) ^ (1 / σ) - 1 ≤ qcat σ k := by
  unfold qcat
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  set x := (2 : ℝ) ^ ((1 : ℝ) / k) - 1 with hx
  have hx0 : 0 ≤ x := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / k) := one_le_rpow (by norm_num) (by positivity)
    linarith
  have hσpos : 0 < σ := by linarith
  have hb : (1 + x) ^ (1 / σ) ≤ 1 + (1 / σ) * x :=
    rpow_one_add_le_one_add_mul_self (by linarith) (by positivity)
      (by rw [div_le_one hσpos]; exact hσ)
  have h1x : 1 + x = (2 : ℝ) ^ ((1 : ℝ) / k) := by rw [hx]; ring
  have hpow : ((1 + x) ^ (1 / σ)) ^ (k : ℝ) = (2 : ℝ) ^ (1 / σ) := by
    rw [h1x, ← rpow_mul (by norm_num : (0:ℝ) ≤ 2), ← rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    field_simp
  have hmono : ((1 + x) ^ (1 / σ)) ^ (k : ℝ) ≤ (1 + (1 / σ) * x) ^ (k : ℝ) :=
    rpow_le_rpow (rpow_nonneg (by linarith) _) hb (le_of_lt hkpos)
  have : (1 + (1 / σ) * x) = 1 + x / σ := by ring
  rw [hpow, this, rpow_natCast] at hmono
  linarith

/-- The finite-length threshold falls to the long-template threshold `2^{1/σ} - 1`. -/
theorem tendsto_qcat {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (qcat σ) atTop (𝓝 ((2 : ℝ) ^ (1 / σ) - 1)) := by
  have h := (tendsto_pow_one_add_rpow (b := 2) (c := 1 / σ) (by norm_num) (by positivity)).sub_const 1
  refine h.congr (fun k => ?_)
  unfold qcat; ring_nf

/-! ### Master share of a winning quasispecies -/

/-- For long templates the master share tends to `q(A-2)/(A-1-q)` with `A = (1+q)^σ`. -/
theorem tendsto_share {σ q : ℝ} (hσ : 0 ≤ σ) (hq : 0 ≤ q) (hA : (1 + q) ^ σ ≠ 1 + q) :
    Tendsto (fun k => shareM q (gK σ q k)) atTop
      (𝓝 (q * ((1 + q) ^ σ - 2) / ((1 + q) ^ σ - 1 - q))) := by
  have hA0 : (1 + q) ^ σ ≠ 0 := (rpow_pos_of_pos (by linarith) σ).ne'
  have hg : Tendsto (gK σ q) atTop (𝓝 ((1 + q) ^ σ)⁻¹) :=
    (tendsto_pow_one_add_rpow (b := 1 + q) (c := σ) (by linarith) hσ).inv₀ hA0
  have hden : 1 - (1 + q) * ((1 + q) ^ σ)⁻¹ ≠ 0 := by
    intro h; apply hA; field_simp at h; linarith
  have hs := ((tendsto_const_nhds (x := q)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (hg.const_mul 2))).div ((tendsto_const_nhds (x := (1 : ℝ))).sub (hg.const_mul (1 + q))) hden
  have e : q * (1 - 2 * ((1 + q) ^ σ)⁻¹) / (1 - (1 + q) * ((1 + q) ^ σ)⁻¹)
      = q * ((1 + q) ^ σ - 2) / ((1 + q) ^ σ - 1 - q) := by
    have h2 : (1 + q) ^ σ - 1 - q ≠ 0 := fun h => hA (by linarith)
    field_simp
    ring
  rw [e] at hs
  exact hs

/-- The master share from the junk-to-master birth-flow ratio `((1-q)/q)(A-1)/(A-2)`. -/
theorem share_of_ratio {q A : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hA : 2 < A) :
    1 / (1 + (1 - q) / q * ((A - 1) / (A - 2))) = q * (A - 2) / (A - 1 - q) := by
  have h1 : A - 2 ≠ 0 := by linarith
  have h2 : A - 1 - q ≠ 0 := by linarith
  have hden : 1 + (1 - q) / q * ((A - 1) / (A - 2)) = (A - 1 - q) / (q * (A - 2)) := by
    field_simp
    ring
  rw [hden, one_div_div]

/-- The master outgrows its junk iff `(1+q)^σ > 2`. -/
theorem rateU_lt_rateM_iff {ν σ q : ℝ} (hν : 0 < ν) (hσ : 0 < σ) (hq : 0 ≤ q) :
    rateU ν σ < rateM ν q ↔ 2 < (1 + q) ^ σ := by
  unfold rateU rateM
  rw [lt_rpow_iff_log_lt (by norm_num) (by linarith), div_lt_iff₀ hσ]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- Theorem (master share): when the master beats its junk, `0 < x_M^* < q`; in particular the
master is a minority of its own quasispecies whenever `q ≤ 1/2`. -/
theorem share_bounds {q A : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hA : 2 < A) :
    0 < q * (A - 2) / (A - 1 - q) ∧ q * (A - 2) / (A - 1 - q) < q ∧
      (q ≤ 1 / 2 → q * (A - 2) / (A - 1 - q) < 1 / 2) := by
  have hlt : q * (A - 2) / (A - 1 - q) < q := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  exact ⟨div_pos (mul_pos hq0 (by linarith)) (by linarith), hlt,
    fun h => lt_of_lt_of_le hlt h⟩

/-! ### Paired copies -/

/-- The duplex rate solves the Euler–Lotka equation `q(1-pok) z/(1 - s z) = 1`, `z = e^{-r/ν}`,
where `s = 1 - qpok - (1-q)perr` is the probability that the parent stays free. -/
theorem duplex_euler_lotka {ν q pok perr : ℝ} (hν : 0 < ν) (hq : 0 < q) (hok : pok < 1)
    (hs : 0 ≤ 1 - q * pok - (1 - q) * perr) :
    let s := 1 - q * pok - (1 - q) * perr
    let z := exp (-(rateDuplex ν q pok perr / ν))
    q * (1 - pok) * z / (1 - s * z) = 1 := by
  intro s z
  have hpos : 0 < q * (1 - pok) := mul_pos hq (by linarith)
  have hsum : 1 + q - 2 * q * pok - (1 - q) * perr = s + q * (1 - pok) := by simp only [s]; ring
  have hden : 0 < s + q * (1 - pok) := by have : 0 ≤ s := hs; linarith
  have hz : z = 1 / (s + q * (1 - pok)) := by
    simp only [z, rateDuplex]
    rw [mul_div_cancel_left₀ _ hν.ne', hsum, exp_neg, exp_log hden, one_div]
  have h1 : 1 - s * z = q * (1 - pok) * z := by rw [hz]; field_simp; ring
  rw [h1, div_self (mul_ne_zero hpos.ne' (by rw [hz]; positivity))]

/-- Theorem (paired copies, i): with symmetric retention the rate is `ν log((1+q)(1-w))`; the
master grows iff `q > w/(1-w)`, and at or below that floor no throughput lets it beat
compartments. -/
theorem duplex_symmetric {ν q w : ℝ} (hν : 0 < ν) (hq : 0 ≤ q) (hw1 : w < 1) :
    rateDuplex ν q w w = ν * log ((1 + q) * (1 - w)) ∧
      (0 < rateDuplex ν q w w ↔ w / (1 - w) < q) ∧
      (q ≤ w / (1 - w) → rateDuplex ν q w w < rateC) := by
  have e : rateDuplex ν q w w = ν * log ((1 + q) * (1 - w)) := by
    unfold rateDuplex; congr 2; ring
  have h1 : 0 < 1 - w := by linarith
  have hiff : 0 < log ((1 + q) * (1 - w)) ↔ w / (1 - w) < q := by
    rw [log_pos_iff (by positivity), div_lt_iff₀ h1]
    constructor <;> intro h <;> nlinarith
  have hiff' : 0 < rateDuplex ν q w w ↔ w / (1 - w) < q := by
    rw [e, ← hiff]
    constructor
    · intro h; by_contra hc; nlinarith
    · intro h; positivity
  refine ⟨e, hiff', fun hfl => ?_⟩
  have hnp : rateDuplex ν q w w ≤ 0 := by
    by_contra hc; exact absurd (hiff'.1 (lt_of_not_ge hc)) (not_lt.2 hfl)
  unfold rateC; linarith [log_two_pos']

/-- Theorem (paired copies, ii): if only mismatched products are retained, the master grows iff
`q > w/(1+w)`. -/
theorem duplex_mismatch_only {ν q w : ℝ} (hν : 0 < ν) (hw : 0 ≤ w)
    (hpos : 0 < 1 + q - (1 - q) * w) :
    0 < rateDuplex ν q 0 w ↔ w / (1 + w) < q := by
  unfold rateDuplex
  rw [show 1 + q - 2 * q * 0 - (1 - q) * w = 1 + q - (1 - q) * w by ring]
  have hiff : 0 < log (1 + q - (1 - q) * w) ↔ w / (1 + w) < q := by
    rw [log_pos_iff hpos.le, div_lt_iff₀ (by linarith)]
    constructor <;> intro h <;> nlinarith
  rw [← hiff]
  constructor
  · intro h; by_contra hc; nlinarith
  · intro h; positivity

/-- Theorem (paired copies, iii): if every mismatched product is retained and no faithful one is,
the rate is `ν log(2q)`, and some throughput lets the master beat compartments iff `q > 1/2`. -/
theorem duplex_all_mismatches {q : ℝ} (hq : 0 < q) :
    (∀ ν, rateDuplex ν q 0 1 = ν * log (2 * q)) ∧
      ((∃ ν, 0 < ν ∧ rateC < rateDuplex ν q 0 1) ↔ 1 / 2 < q) := by
  have e : ∀ ν, rateDuplex ν q 0 1 = ν * log (2 * q) := fun ν => by
    unfold rateDuplex; congr 2; ring
  refine ⟨e, ⟨fun ⟨ν, hν, h⟩ => ?_, fun h => ?_⟩⟩
  · rw [e] at h; unfold rateC at h
    have hl := log_two_pos'
    have : 0 < log (2 * q) := by
      by_contra hc; nlinarith
    rw [log_pos_iff (by positivity)] at this; linarith
  · have hl : 0 < log (2 * q) := log_pos (by linarith)
    refine ⟨2 * log 2 / log (2 * q), by positivity, ?_⟩
    rw [e]; unfold rateC
    rw [div_mul_cancel₀ _ hl.ne']; linarith [log_two_pos']

end GeneticTakeoverProof
