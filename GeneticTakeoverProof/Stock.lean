module

public import GeneticTakeoverProof.Defs

/-!
# A finite stock of monomer (development file)

Activity `ω(m) = m/(m + K_m)`; Paper I chemistry `b = 5`, `ℓ = 1/8`, `p = 4`.
-/

@[expose] public section

open Real Set Filter Topology

namespace GeneticTakeoverProof

open GeneticTakeover

/-! ### Operational time and the polarized ray -/

/-- Theorem (clock, i): multiplying every rate by a common factor leaves every jump probability
unchanged. -/
theorem uniform_jump_invariant {ι : Type*} (s : Finset ι) (r : ι → ℝ) {ω : ℝ} (hω : ω ≠ 0)
    (i : ι) : ω * r i / ∑ j ∈ s, ω * r j = r i / ∑ j ∈ s, r j := by
  rw [← Finset.mul_sum, mul_div_mul_left _ _ hω]

/-- Theorem (clock, ii): on Paper I's isobaric polarized ray (`H = (h+1)/2`, `J = (h-1)/2`,
contrast `J s² = p a` with `a = Jp - 2ℓ - 2h/p`), births at activity `ω` give the exact growth
rate `bω - 2ℓ - p`. -/
theorem ray_growth_exact {b ω ℓ p h s : ℝ} (hp : 0 < p)
    (hs : (h - 1) / 2 * s ^ 2 = p * ((h - 1) / 2 * p - 2 * ℓ - 2 * h / p)) :
    (b * ω * p + 2 * h - (h + 1) / 2 * p ^ 2 + (h - 1) / 2 * s ^ 2) / p = b * ω - 2 * ℓ - p := by
  rw [hs]
  field_simp
  ring

/-- Theorem (clock, ii): polarized compartments shrink iff `ω ≤ (2ℓ+p)/b`, which is `17/20` for
the benchmark, i.e. iff `m ≤ (17/3) K_m`. -/
theorem shrink_iff {b ℓ p ω : ℝ} (hb : 0 < b) :
    b * ω - 2 * ℓ - p ≤ 0 ↔ ω ≤ (2 * ℓ + p) / b := by
  rw [le_div_iff₀ hb]
  constructor <;> intro h <;> linarith

theorem benchmark_threshold {Km m : ℝ} (hKm : 0 < Km) (hm : 0 ≤ m) :
    (2 * (1 / 8 : ℝ) + 4) / 5 = 17 / 20 ∧ (activity Km m ≤ 17 / 20 ↔ m ≤ 17 / 3 * Km) := by
  refine ⟨by norm_num, ?_⟩
  unfold activity
  rw [div_le_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-- Theorem (clock, iii): in a fixed volume, `p = B := bω - 2ℓ` and `d² = Z(B)` is an equilibrium
of `d' = d(bω - 2ℓ - p)`, `p' = bω p - H p² + J d² + 2h`. -/
theorem fixed_volume_equilibrium {b ω ℓ h d : ℝ} (hh : 1 < h)
    (hd : d ^ 2 = (b * ω - 2 * ℓ) ^ 2 - 4 * (ℓ * (b * ω - 2 * ℓ) + h) / (h - 1)) :
    d * (b * ω - 2 * ℓ - (b * ω - 2 * ℓ)) = 0 ∧
      b * ω * (b * ω - 2 * ℓ) - (h + 1) / 2 * (b * ω - 2 * ℓ) ^ 2 + (h - 1) / 2 * d ^ 2 + 2 * h
        = 0 := by
  refine ⟨by ring, ?_⟩
  rw [hd]
  have : h - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Theorem (clock, iv): scarcity favours templates: `ν(ω) ≥ ν₀`, and `ν(ω) → ∞` as
`ω ↓ ω_crit = c/b`, where `c = 2ℓ + p`. -/
theorem throughput_amplification {ν₀ b c : ℝ} (hν : 0 < ν₀) (hc : 0 < c) (hcb : c < b) :
    (∀ ω, ω ≤ 1 → c < b * ω → ν₀ ≤ nuSel ν₀ b c ω) ∧
      Tendsto (nuSel ν₀ b c) (𝓝[>] (c / b)) atTop := by
  have hb : 0 < b := by linarith
  refine ⟨fun ω hω1 hgrow => ?_, ?_⟩
  · unfold nuSel
    have hd : 0 < b * ω - c := by linarith
    rw [le_div_iff₀ hd]
    have : b * ω - c ≤ ω * (b - c) := by nlinarith
    nlinarith
  · -- numerator tends to a positive constant, denominator to `0⁺`
    have hnum : Tendsto (fun ω => ν₀ * (ω * (b - c))) (𝓝[>] (c / b))
        (𝓝 (ν₀ * (c / b * (b - c)))) :=
      (((continuous_id.mul continuous_const).const_mul ν₀).tendsto _).mono_left
        nhdsWithin_le_nhds
    have hpos : 0 < ν₀ * (c / b * (b - c)) := by
      have : 0 < c / b := div_pos hc hb
      have : 0 < b - c := by linarith
      positivity
    have hden : Tendsto (fun ω => b * ω - c) (𝓝[>] (c / b)) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have : Tendsto (fun ω => b * ω - c) (𝓝 (c / b)) (𝓝 (b * (c / b) - c)) :=
          ((continuous_const.mul continuous_id).sub continuous_const).tendsto _
        rw [show b * (c / b) - c = 0 by field_simp; ring] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ω hω
        simp only [mem_Ioi] at hω ⊢
        rw [div_lt_iff₀ hb] at hω; linarith
    have hinv := tendsto_inv_nhdsGT_zero.comp hden
    have := hnum.pos_mul_atTop hpos hinv
    refine this.congr (fun ω => ?_)
    simp [nuSel, div_eq_mul_inv]

/-! ### Sequestration -/

lemma expm1_gt {β : ℝ} (hβ : 0 < β) : β < exp β - 1 := by
  linarith [add_one_lt_exp hβ.ne']

/-- Renewal-reward form: with the abort point `F` exponential of rate `β` along the template,
`J_seq = v · E[F 1{F<1}] / E[min(F, 1)]`. -/
theorem Jseq_renewal {v β : ℝ} (hβ : 0 < β) :
    Jseq v β = v * (∫ t in (0 : ℝ)..1, t * (β * exp (-(β * t)))) /
      ((∫ t in (0 : ℝ)..1, t * (β * exp (-(β * t)))) + exp (-β)) := by
  have hI : ∫ t in (0 : ℝ)..1, t * (β * exp (-(β * t))) = (1 - (1 + β) * exp (-β)) / β := by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t => -(t + 1 / β) * exp (-(β * t))) (t * (β * exp (-(β * t)))) t := by
      intro t _
      have h1 : HasDerivAt (fun t => -(β * t)) (-β) t := by
        simpa using (hasDerivAt_id t).const_mul (-β)
      have hA : HasDerivAt (fun t => -(t + 1 / β)) (-1) t :=
        ((hasDerivAt_id t).add_const (1 / β)).neg
      have hB : HasDerivAt (fun t => exp (-(β * t))) (exp (-(β * t)) * (-β)) t := h1.exp
      convert hA.mul hB using 1
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun t : ℝ => t * (β * exp (-(β * t)))).intervalIntegrable _ _)]
    simp only [mul_one, mul_zero, neg_zero, exp_zero, zero_add]
    field_simp
    ring
  rw [hI]
  have he : 0 < exp β - 1 := by linarith [expm1_gt hβ]
  have hE : exp (-β) = 1 / exp β := by rw [exp_neg, one_div]
  have hpos : 0 < exp β := exp_pos β
  have hden : (1 - (1 + β) * exp (-β)) / β + exp (-β) = (1 - exp (-β)) / β := by
    field_simp; ring
  rw [hden]
  unfold Jseq
  rw [hE]
  field_simp
  ring

theorem Jseq_pos {v β : ℝ} (hv : 0 < v) (hβ : 0 < β) : 0 < Jseq v β := by
  unfold Jseq
  have h := expm1_gt hβ
  have : β / (exp β - 1) < 1 := by rw [div_lt_one (by linarith)]; exact h
  nlinarith

theorem Jseq_lt {v β : ℝ} (hv : 0 < v) (hβ : 0 < β) : Jseq v β < v := by
  unfold Jseq
  have h := expm1_gt hβ
  have : 0 < β / (exp β - 1) := div_pos hβ (by linarith)
  nlinarith

/-- More abortion sequesters more monomer. -/
theorem Jseq_strictMonoOn {v : ℝ} (hv : 0 < v) : StrictMonoOn (Jseq v) (Ioi 0) := by
  intro x hx y hy hxy
  have hx' : (0 : ℝ) < x := hx
  have hy' : (0 : ℝ) < y := hy
  have hs : (exp x - 1) / x < (exp y - 1) / y := by
    have h := strictConvexOn_exp.secant_strict_mono (a := 0) (x := x) (y := y) (mem_univ _)
      (mem_univ _) (mem_univ _) hx'.ne' hy'.ne' hxy
    simpa using h
  have ex : 0 < exp x - 1 := by linarith [expm1_gt hx']
  have ey : 0 < exp y - 1 := by linarith [expm1_gt hy']
  have key : y / (exp y - 1) < x / (exp x - 1) := by
    rw [div_lt_div_iff₀ ey ex]
    rw [div_lt_div_iff₀ hx' hy'] at hs
    linarith
  unfold Jseq
  nlinarith

lemma balance_strictMonoOn {Km NJ γ : ℝ} (hKm : 0 < Km) (hNJ : 0 ≤ NJ) (hγ : 0 < γ) :
    StrictMonoOn (balance Km NJ γ) (Ici 0) := by
  intro x hx y hy hxy
  simp only [mem_Ici] at hx hy
  have hxK : 0 < x + Km := by linarith
  have hyK : 0 < y + Km := by linarith
  have hmono : x / (x + Km) ≤ y / (y + Km) := by
    rw [div_le_div_iff₀ hxK hyK]; nlinarith
  have : NJ * activity Km x / γ ≤ NJ * activity Km y / γ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmono hNJ) hγ.le
  unfold balance; linarith

/-- Theorem (washout, ii): the stationary free stock is unique and positive, and compartments
wash out (`m^* < m_crit`) iff `γ < γ_crit = N J ω(m_crit)/(S₀ - m_crit)`. -/
theorem washout {Km NJ γ S0 mc : ℝ} (hKm : 0 < Km) (hNJ : 0 ≤ NJ) (hγ : 0 < γ) (hS0 : 0 < S0) :
    (∃! m, 0 ≤ m ∧ balance Km NJ γ m = S0) ∧
      (∀ m, 0 ≤ m → balance Km NJ γ m = S0 → 0 < m ∧
        (0 ≤ mc → mc < S0 → (m < mc ↔ γ < NJ * activity Km mc / (S0 - mc)))) := by
  have hmono := balance_strictMonoOn hKm hNJ hγ
  have hcont : ContinuousOn (balance Km NJ γ) (Icc 0 S0) := by
    intro x hx
    have : 0 < x + Km := by linarith [hx.1]
    apply ContinuousAt.continuousWithinAt
    unfold balance activity
    apply ContinuousAt.add continuousAt_id
    apply ContinuousAt.div_const
    exact continuousAt_const.mul (continuousAt_id.div (by fun_prop) this.ne')
  have h0 : balance Km NJ γ 0 = 0 := by simp [balance, activity]
  have hS : S0 ≤ balance Km NJ γ S0 := by
    unfold balance activity
    have : 0 ≤ NJ * (S0 / (S0 + Km)) / γ := by positivity
    linarith
  obtain ⟨m, hm, hmS⟩ := intermediate_value_Icc hS0.le hcont ⟨by rw [h0]; exact hS0.le, hS⟩
  refine ⟨⟨m, ⟨hm.1, hmS⟩, fun y ⟨hy0, hyS⟩ => hmono.injOn hy0 hm.1 (hyS.trans hmS.symm)⟩, ?_⟩
  intro m hm0 hmS
  refine ⟨lt_of_le_of_ne hm0 (fun h => by rw [← h, h0] at hmS; linarith), fun hmc0 hmcS => ?_⟩
  rw [← hmono.lt_iff_lt hm0 hmc0, hmS]
  unfold balance
  have hd : 0 < S0 - mc := by linarith
  rw [lt_div_iff₀ hd, ← sub_lt_iff_lt_add', lt_div_iff₀ hγ]
  constructor <;> intro h <;> linarith

/-! ### The abortion–sequestration window -/

/-- Theorem (window): `γ_crit` is strictly increasing in `α`; the viable abortion probabilities
`{α ≥ α_min : γ_crit(α) < γ}` form an initial segment of `[α_min, ∞)`, nonempty iff
`γ > γ_crit(α_min)`, and empty without recycling. -/
theorem abortion_window {NT v c ωc S0 mc αmin γ : ℝ} (hN : 0 < NT) (hv : 0 < v) (hc : 0 < c)
    (hωc : 0 < ωc) (hS : mc < S0) (hmin : 0 < αmin) :
    StrictMonoOn (gammaCrit NT v c ωc S0 mc) (Ioi 0) ∧
      (∀ α α₂, αmin ≤ α → α ≤ α₂ → gammaCrit NT v c ωc S0 mc α₂ < γ →
        gammaCrit NT v c ωc S0 mc α < γ) ∧
      ((∃ α, αmin ≤ α ∧ gammaCrit NT v c ωc S0 mc α < γ) ↔
        gammaCrit NT v c ωc S0 mc αmin < γ) ∧
      (γ = 0 → ∀ α, αmin ≤ α → ¬ gammaCrit NT v c ωc S0 mc α < γ) := by
  have hmono : StrictMonoOn (gammaCrit NT v c ωc S0 mc) (Ioi 0) := by
    intro x hx y hy hxy
    have hx' : (0 : ℝ) < x := hx
    have hy' : (0 : ℝ) < y := hy
    have hJ := Jseq_strictMonoOn hv (show c * x ∈ Ioi (0 : ℝ) from mul_pos hc hx')
      (show c * y ∈ Ioi (0 : ℝ) from mul_pos hc hy') (by nlinarith)
    unfold gammaCrit
    apply div_lt_div_of_pos_right _ (by linarith)
    have : 0 < NT * ωc := mul_pos hN hωc
    nlinarith
  have hlow : ∀ α α₂, αmin ≤ α → α ≤ α₂ → gammaCrit NT v c ωc S0 mc α₂ < γ →
      gammaCrit NT v c ωc S0 mc α < γ := by
    intro α α₂ h1 h2 hv2
    rcases eq_or_lt_of_le h2 with h | h
    · rw [h]; exact hv2
    · exact lt_trans (hmono (show α ∈ Ioi (0 : ℝ) from lt_of_lt_of_le hmin h1)
        (show α₂ ∈ Ioi (0 : ℝ) from lt_of_lt_of_le hmin (h1.trans h.le)) h) hv2
  refine ⟨hmono, hlow, ⟨fun ⟨α, hα, hg⟩ => hlow αmin α le_rfl hα hg, fun h => ⟨αmin, le_rfl, h⟩⟩,
    fun hγ α hα => ?_⟩
  rw [hγ, not_lt]
  unfold gammaCrit
  have := Jseq_pos hv (mul_pos hc (lt_of_lt_of_le hmin hα))
  apply div_nonneg _ (by linarith)
  positivity

/-! ### Biomass and the stock's stationary law -/

/-- Proposition (biomass, i): if the guaranteed surplus is at least `m_crit = ω_c K_m/(1-ω_c)`,
the activity never falls below `ω_c`. -/
theorem no_starvation_of_surplus {Mtot n B O N Bmax Omax m Km ωc : ℝ} (hm : m = Mtot - n - B - O)
    (hn : n ≤ N) (hB : B ≤ Bmax) (hO : O ≤ Omax) (hKm : 0 < Km) (hc0 : 0 ≤ ωc) (hc1 : ωc < 1)
    (hsur : ωc * Km / (1 - ωc) ≤ Mtot - N - Bmax - Omax) : ωc ≤ activity Km m := by
  have hlow : Mtot - N - Bmax - Omax ≤ m := by linarith
  have h2 : 0 < 1 - ωc := by linarith
  have hq : 0 ≤ ωc * Km / (1 - ωc) := div_nonneg (mul_nonneg hc0 hKm.le) h2.le
  have h1 : 0 < m + Km := by linarith
  unfold activity
  rw [le_div_iff₀ h1]
  have : ωc * Km ≤ m * (1 - ωc) := by
    have := (div_le_iff₀ h2).1 (le_trans hsur hlow)
    linarith
  linarith

/-- Proposition (biomass, ii): division beside a template of length `k` needs `M_tot ≥ N + k`. -/
theorem division_needs_template_surplus {Mtot N k B O m : ℕ} (hcons : N + B + O + m = Mtot)
    (hB : k ≤ B) : N + k ≤ Mtot := by
  omega

/-- Proposition (biomass, iii): without recycling each abort sequesters at least one unit, so at
most `M_tot` aborts occur. -/
theorem finite_aborts {n Mtot : ℕ} (len : ℕ → ℕ) (hlen : ∀ i ∈ Finset.range n, 1 ≤ len i)
    (htot : ∑ i ∈ Finset.range n, len i ≤ Mtot) : n ≤ Mtot := by
  have : ∑ i ∈ Finset.range n, (1 : ℕ) ≤ ∑ i ∈ Finset.range n, len i := Finset.sum_le_sum hlen
  simp at this
  omega

/-- Proposition (concentration): the stationary law of a birth–death chain whose ratio
`π(n+1)/π(n) = λ(n)/(γ(n+1))` has `λ` nonincreasing is log-concave. -/
theorem stationary_logConcave {μ lam : ℕ → ℝ} {γ : ℝ} (hγ : 0 < γ) (hμ : ∀ n, 0 ≤ μ n)
    (hlam : Antitone lam) (hlam0 : ∀ n, 0 ≤ lam n)
    (hbal : ∀ n, μ (n + 1) = μ n * lam n / (γ * (n + 1))) (n : ℕ) :
    μ n * μ (n + 2) ≤ μ (n + 1) ^ 2 := by
  have h1 := hbal n
  have h2 := hbal (n + 1)
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hn2 : (0 : ℝ) < (n + 1 : ℕ) + 1 := by positivity
  rw [h2]
  have hr : lam (n + 1) / (γ * ((n + 1 : ℕ) + 1)) ≤ lam n / (γ * (n + 1)) := by
    apply div_le_div₀ (hlam0 n) (hlam (Nat.le_succ n)) (by positivity)
    apply mul_le_mul_of_nonneg_left _ hγ.le; push_cast; linarith
  calc μ n * (μ (n + 1) * lam (n + 1) / (γ * ((n + 1 : ℕ) + 1)))
      = μ n * μ (n + 1) * (lam (n + 1) / (γ * ((n + 1 : ℕ) + 1))) := by ring
    _ ≤ μ n * μ (n + 1) * (lam n / (γ * (n + 1))) :=
        mul_le_mul_of_nonneg_left hr (mul_nonneg (hμ n) (hμ (n + 1)))
    _ = μ (n + 1) * (μ n * lam n / (γ * (n + 1))) := by ring
    _ = μ (n + 1) ^ 2 := by rw [← h1]; ring

/-- The stock-limited birth rate is nonnegative and nonincreasing. Births are
suppressed at the last feasible count, including when the stock is not a multiple of `l0`. -/
theorem oligomer_rate_antitone {Ω ct s0 l0 Km : ℝ} (hΩ : 0 < Ω) (hct : 0 ≤ ct) (hs0 : 0 ≤ s0)
    (hl0 : 0 < l0) (hKm : 0 < Km) :
    (∀ n, 0 ≤ oligomerBirth Ω ct s0 l0 Km n) ∧ Antitone (oligomerBirth Ω ct s0 l0 Km) := by
  have stock {n : ℕ} (hn : n < ⌊Ω * s0 / l0⌋₊) : 0 ≤ Ω * s0 - l0 * n := by
    have hf := Nat.floor_le (div_nonneg (mul_nonneg hΩ.le hs0) hl0.le)
    have hn' : (n : ℝ) ≤ (⌊Ω * s0 / l0⌋₊ : ℝ) := by exact_mod_cast hn.le
    have h := (le_div_iff₀ hl0).mp (hn'.trans hf)
    nlinarith
  have nonneg (n : ℕ) : 0 ≤ oligomerBirth Ω ct s0 l0 Km n := by
    unfold oligomerBirth
    split_ifs with hn
    · exact div_nonneg (mul_nonneg (mul_nonneg hΩ.le hct)
        (div_nonneg (stock hn) (by linarith [stock hn]))) hl0.le
    · exact le_rfl
  refine ⟨nonneg, ?_⟩
  intro m n hmn
  by_cases hn : n < ⌊Ω * s0 / l0⌋₊
  · have hm := lt_of_le_of_lt hmn hn
    simp only [oligomerBirth, ite_eq_left hn, ite_eq_left hm]
    apply div_le_div_of_nonneg_right _ hl0.le
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hΩ.le hct)
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have hle : Ω * s0 - l0 * n ≤ Ω * s0 - l0 * m := by nlinarith
    unfold activity
    rw [div_le_div_iff₀ (by linarith [stock hn]) (by linarith [stock hm])]
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) hKm.le]
  · simpa only [oligomerBirth, ite_eq_right hn] using (nonneg m)

/-- For births `oligomerBirth` and recycling deaths at rate `γ n`, there exists a
normalized nonnegative law supported on the feasible counts. Its adjacent stationary fluxes
balance and the law is log-concave, including its zero extension above the capacity. -/
theorem oligomer_stationary_law {Ω ct s0 l0 Km γ : ℝ} (hΩ : 0 < Ω) (hct : 0 ≤ ct)
    (hs0 : 0 ≤ s0) (hl0 : 0 < l0) (hKm : 0 < Km) (hγ : 0 < γ) :
    let N := ⌊Ω * s0 / l0⌋₊
    let birth := oligomerBirth Ω ct s0 l0 Km
    ∃ μ : ℕ → ℝ, (∀ n, 0 ≤ μ n) ∧ (∀ n, N < n → μ n = 0) ∧
      (∑ n ∈ Finset.range (N + 1), μ n) = 1 ∧
      (∀ n, μ n * birth n = μ (n + 1) * (γ * (n + 1))) ∧
      (∀ n, μ n * μ (n + 2) ≤ μ (n + 1) ^ 2) := by
  let N := ⌊Ω * s0 / l0⌋₊
  let birth := oligomerBirth Ω ct s0 l0 Km
  obtain ⟨hb, hmono⟩ := oligomer_rate_antitone hΩ hct hs0 hl0 hKm
  let w := fun n : ℕ => ∏ i ∈ Finset.range n, birth i / (γ * (i + 1))
  let Z := ∑ n ∈ Finset.range (N + 1), w n
  have hw (n : ℕ) : 0 ≤ w n := Finset.prod_nonneg fun i _ =>
    div_nonneg (hb i) (by positivity)
  have step (n : ℕ) : w (n + 1) = w n * (birth n / (γ * (n + 1))) :=
    Finset.prod_range_succ _ n
  have hZ : 0 < Z := Finset.sum_pos' (fun n _ => hw n)
    ⟨0, Finset.mem_range.mpr (by omega), by simp [w]⟩
  let μ := fun n => w n / Z
  have hμ n : 0 ≤ μ n := div_nonneg (hw n) hZ.le
  have next_mass (n : ℕ) : μ (n + 1) = μ n * birth n / (γ * (n + 1)) := by
    dsimp only [μ]
    rw [step]
    ring
  refine ⟨μ, hμ, ?_, ?_, ?_, stationary_logConcave hγ hμ hmono hb next_mass⟩
  · intro n hn
    cases n with
    | zero => omega
    | succ j =>
      have hj : ¬ j < N := by omega
      have hz : birth j = 0 := ite_eq_right hj
      rw [next_mass, hz, mul_zero, zero_div]
  · change (∑ n ∈ Finset.range (N + 1), w n / Z) = 1
    rw [← Finset.sum_div]
    exact div_self hZ.ne'
  · intro n
    rw [next_mass, div_mul_cancel₀ _ (by positivity)]

end GeneticTakeoverProof
