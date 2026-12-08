module

public import GeneticTakeoverProof.Window

/-!
# Integer throughput, the fidelity floor and its sharpness (development file)

Theorems 2 and 3 of the manuscript at the level of the long-template laws, together with the
finite-state first-step bound behind the floor `Ψ_* ≤ q` for every compositional chain.
-/

@[expose] public section

open Finset Filter Topology

namespace GeneticTakeoverProof

open GeneticTakeover

/-! ### Integer throughput -/

/-- At integer throughput the long-template series has the closed form of Theorem 2. -/
theorem S_nat {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    S n y = ((1 - y ^ (n - 1)) / (1 - y) + 3 / 4 * y ^ (n - 1)) / (1 - y ^ n / 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hS := S_eq_St (x := ((m + 1 : ℕ) : ℝ)) (p := m + 1) (d := 1) (by omega) one_pos
    (by simp) hy0 hy1
  rw [hS]
  have hm : ∀ j ∈ range m, Dminus (m + 1) 1 (j + 1) = 0 := fun j hj => by
    unfold Dminus; rw [mul_one]; exact Nat.div_eq_of_lt (by simp at hj; omega)
  have hp : ∀ j ∈ range (m + 1), Dplus (m + 1) 1 (j + 1) = 0 := fun j hj => by
    unfold Dplus; rw [mul_one]; exact Nat.div_eq_of_lt (by simp at hj; omega)
  have hlast : Dminus (m + 1) 1 (m + 1) = 1 := by unfold Dminus; simp
  have hy : y ≠ 1 := ne_of_lt hy1
  have hd : 1 - y ^ (m + 1) * (1 / 2 : ℝ) ^ 1 ≠ 0 := by
    have : y ^ (m + 1) ≤ 1 := pow_le_one₀ hy0 hy1.le
    intro h; nlinarith
  have hSm : ∑ j ∈ range (m + 1), y ^ j * (1 / 2 : ℝ) ^ Dminus (m + 1) 1 (j + 1)
      = ∑ j ∈ range m, y ^ j + y ^ m / 2 := by
    rw [sum_range_succ, hlast, sum_congr rfl (fun j hj => by rw [hm j hj, pow_zero, mul_one])]
    ring
  have hSp : ∑ j ∈ range (m + 1), y ^ j * (1 / 2 : ℝ) ^ Dplus (m + 1) 1 (j + 1)
      = ∑ j ∈ range (m + 1), y ^ j :=
    sum_congr rfl (fun j hj => by rw [hp j hj, pow_zero, mul_one])
  unfold St Sm Sp blockS
  rw [hSm, hSp, sum_range_succ (fun j => y ^ j), geom_sum_eq hy, Nat.add_sub_cancel]
  have h1 : y - 1 ≠ 0 := sub_ne_zero.mpr hy
  have h2 : 1 - y ≠ 0 := fun h => h1 (by linarith)
  have h3 : 1 - y ^ (m + 1) / 2 ≠ 0 := by simpa [div_eq_mul_inv] using hd
  field_simp
  ring

/-- Neutral mutants: `S(1, y) = (3/4)/(1 - y/2)`. -/
lemma S_one {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) : S 1 y = 3 / 4 / (1 - y / 2) := by
  have := S_nat (n := 1) le_rfl hy0 hy1
  simp only [Nat.cast_one, Nat.sub_self, pow_zero, sub_self, zero_div, zero_add, mul_one,
    pow_one] at this
  rw [this]

/-! ### The finite-state floor -/

/-- First-step bound. `P` is a substochastic kernel (the compositional transition over one copying
attempt), and `ψ` satisfies `ψ i ≤ ∑_j P i j (α + β ψ j + γ ψ i₀)`. Then `ψ ≤ α / (1 - (β+γ))`. -/
theorem first_step_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : ι → ι → ℝ) (hP : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j ≤ 1)
    (ψ : ι → ℝ) (i0 : ι) (α β γ : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hβγ : β + γ < 1)
    (h : ∀ i, ψ i ≤ ∑ j, P i j * (α + β * ψ j + γ * ψ i0)) :
    ∀ i, ψ i ≤ α / (1 - (β + γ)) := by
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ ψ Finset.univ_nonempty
  have hm' : ∀ j, ψ j ≤ ψ m := fun j => hm j (Finset.mem_univ j)
  have step : ψ m ≤ (∑ j, P m j) * (α + (β + γ) * ψ m) := by
    calc ψ m ≤ ∑ j, P m j * (α + β * ψ j + γ * ψ i0) := h m
      _ ≤ ∑ j, P m j * (α + (β + γ) * ψ m) := by
          apply Finset.sum_le_sum
          intro j _
          apply mul_le_mul_of_nonneg_left _ (hP m j)
          nlinarith [hm' j, hm' i0]
      _ = (∑ j, P m j) * (α + (β + γ) * ψ m) := by rw [Finset.sum_mul]
  have hs : 0 ≤ ∑ j, P m j := Finset.sum_nonneg (fun j _ => hP m j)
  have key : ψ m * (1 - (β + γ)) ≤ α := by
    by_cases hc : 0 ≤ α + (β + γ) * ψ m
    · have : ψ m ≤ α + (β + γ) * ψ m := by
        calc ψ m ≤ (∑ j, P m j) * (α + (β + γ) * ψ m) := step
          _ ≤ 1 * (α + (β + γ) * ψ m) := mul_le_mul_of_nonneg_right (hrow m) hc
          _ = _ := one_mul _
      nlinarith
    · have hc : α + (β + γ) * ψ m < 0 := lt_of_not_ge hc
      have : ψ m ≤ 0 := by
        calc ψ m ≤ (∑ j, P m j) * (α + (β + γ) * ψ m) := step
          _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs hc.le
      nlinarith
  intro i
  have h1 : 0 < 1 - (β + γ) := by linarith
  rw [le_div_iff₀ h1]
  nlinarith [hm' i]

/-- The race in a general compositional chain: a faithful cross copy wins (`q/2`), a faithful
self copy continues (`q/2`), an unfaithful cross copy restarts the race (`(1-q)/2`) and an
unfaithful self copy loses. Any solution of these first-step inequalities obeys `Ξ ≤ q`. -/
theorem race_le_fidelity_chain {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : ι → ι → ℝ) (hP : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j ≤ 1)
    (h : ι → ℝ) (i0 : ι) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hh : ∀ i, h i ≤ ∑ j, P i j * (q / 2 + q / 2 * h j + (1 - q) / 2 * h i0)) :
    ∀ i, h i ≤ q := by
  intro i
  have := first_step_bound P hP hrow h i0 (q / 2) (q / 2) ((1 - q) / 2) (by linarith)
    (by linarith) (by linarith) (by linarith) hh i
  have e : q / 2 / (1 - (q / 2 + (1 - q) / 2)) = q := by field_simp; ring
  linarith [e ▸ this]

/-- The unprotected master in a general compositional chain: with race value `0 ≤ Ξ ≤ q`, any
solution of the first-step inequalities of the exact decomposition obeys `Ψ_* ≤ q`. -/
theorem master_le_fidelity_chain {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : ι → ι → ℝ) (hP : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j ≤ 1)
    (ψ : ι → ℝ) (q Ξ : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hΞ0 : 0 ≤ Ξ) (hΞq : Ξ ≤ q)
    (hψ : ∀ i, ψ i ≤ ∑ j, P i j * ((q / 2 + (1 - q) / 2 * Ξ) + q / 2 * ψ j)) :
    ∀ i, ψ i ≤ q := by
  intro i
  have hψ' : ∀ k, ψ k ≤ ∑ j, P k j * ((q / 2 + (1 - q) / 2 * Ξ) + q / 2 * ψ j + 0 * ψ i) := by
    intro k; simpa using hψ k
  have hb := first_step_bound P hP hrow ψ i (q / 2 + (1 - q) / 2 * Ξ) (q / 2) 0
    (by nlinarith) (by linarith) le_rfl (by linarith) hψ' i
  have hd : 0 < 1 - (q / 2 + 0) := by linarith
  have : (q / 2 + (1 - q) / 2 * Ξ) / (1 - (q / 2 + 0)) ≤ q := by
    rw [div_le_iff₀ hd]; nlinarith
  linarith

/-! ### High throughput -/

lemma weight_eq_one {x : ℝ} {j : ℕ} (hj : (j : ℝ) < x) : weight x j = 1 := by
  have hset : {g : ℕ | 1 ≤ g ∧ (g : ℝ) * x < (j : ℝ)} = ∅ := by
    ext g; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
    intro hg; have : (1 : ℝ) ≤ g := by exact_mod_cast hg
    have hx : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    nlinarith
  have hnt : ¬ Tie x j := by
    rintro ⟨g, hg, he⟩; have : (1 : ℝ) ≤ g := by exact_mod_cast hg
    have hx : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    nlinarith
  unfold weight divBefore; rw [hset, Set.ncard_empty, ite_eq_right hnt]; norm_num

/-- As the throughput grows, `S(x, y) ↑ 1/(1-y)`. -/
theorem tendsto_S_atTop {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    Tendsto (fun x => S x y) atTop (𝓝 (1 - y)⁻¹) := by
  rw [← tsum_geometric_of_lt_one hy0 hy1]
  unfold S
  apply tendsto_tsum_of_dominated_convergence (bound := fun j => y ^ j)
    (summable_geometric_of_lt_one hy0 hy1)
  · intro j
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop ((j + 1 : ℕ) : ℝ)] with x hx
    rw [weight_eq_one hx, mul_one]
  · refine Eventually.of_forall fun x j => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hy0 j) (weight_nonneg x _))]
    exact mul_le_of_le_one_right (pow_nonneg hy0 j) (weight_le_one x _)

/-- Sharpness of the floor: with fast throughput and slow mutants, `Ψ_*^∞ → q`. -/
theorem tendsto_psiU_fidelity {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Tendsto (fun p : ℝ × ℝ => psiU p.1 p.2 q) (atTop ×ˢ atTop) (𝓝 q) := by
  have hA := tendsto_S_atTop (y := q / 2) (by linarith) (by linarith)
  have h1 : Tendsto (fun p : ℝ × ℝ => S p.1 (q / 2)) (atTop ×ˢ atTop) (𝓝 (1 - q / 2)⁻¹) :=
    hA.comp tendsto_fst
  have h2 : Tendsto (fun p : ℝ × ℝ => S p.2 (q / 2)) (atTop ×ˢ atTop) (𝓝 (1 - q / 2)⁻¹) :=
    hA.comp tendsto_snd
  have hne : 1 - (1 - q) * (1 - q / 2)⁻¹ / 2 ≠ 0 := by
    have : (1 - q / 2)⁻¹ = 2 / (2 - q) := by field_simp
    have h2q : 0 < 2 - q := by linarith
    rw [this, show 1 - (1 - q) * (2 / (2 - q)) / 2 = 1 / (2 - q) by field_simp; ring]
    positivity
  have hr := ((tendsto_const_nhds (x := q / 2)).mul h2).div
    ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (((tendsto_const_nhds (x := 1 - q)).mul h2).div_const 2)) hne
  have hl := ((tendsto_const_nhds (x := q / 2)).add
    ((tendsto_const_nhds (x := (1 - q) / 2)).mul hr)).mul h1
  have e : (q / 2 + (1 - q) / 2 * (q / 2 * (1 - q / 2)⁻¹ / (1 - (1 - q) * (1 - q / 2)⁻¹ / 2))) *
      (1 - q / 2)⁻¹ = q := by
    have h2q : (2 - q) ≠ 0 := by intro h; linarith
    have : (1 - q / 2)⁻¹ = 2 / (2 - q) := by field_simp
    rw [this]; field_simp; ring
  rw [e] at hl
  refine hl.congr (fun p => ?_)
  unfold psiU lawU race; rfl

/-- The protected master wins almost surely at high throughput, at every positive fidelity. -/
theorem tendsto_psiP_one {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    Tendsto (fun ν => psiP ν q) atTop (𝓝 1) := by
  have h := (tendsto_S_atTop (y := 1 - q / 2) (by linarith) (by linarith)).const_mul (q / 2)
  have e : q / 2 * (1 - (1 - q / 2))⁻¹ = 1 := by
    rw [show 1 - (1 - q / 2) = q / 2 by ring]; field_simp
  rw [e] at h
  exact h

/-- At `ν = 2` and `q = 1/2` the protected master has `25/46 > 1/2`, which no unprotected master
can reach. -/
theorem protected_beats_floor (σ : ℝ) :
    psiP 2 (1 / 2) = 25 / 46 ∧ psiU 2 σ (1 / 2) ≤ 1 / 2 := by
  refine ⟨?_, psiU_le_fidelity 2 σ (by norm_num) (by norm_num)⟩
  unfold psiP
  rw [S_eq_St (p := 2) (d := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num [St, Sm, Sp, blockS, Dminus, Dplus, sum_range_succ]

/-! ### Neutral mutants -/

/-- With mutants as fast as the master the race has the closed form `Ξ = 3q/(5+q)`. -/
theorem race_neutral {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : race 1 q = 3 * q / (5 + q) := by
  unfold race
  rw [S_one (by linarith) (by linarith)]
  have h1 : (4 - q) ≠ 0 := by intro h; linarith
  have h2 : (5 + q) ≠ 0 := by intro h; linarith
  have h3 : (1 - q / 2 / 2) = (4 - q) / 4 := by ring
  rw [h3]
  have h4 : 1 - (1 - q) * (3 / 4 / ((4 - q) / 4)) / 2 = (5 + q) / (2 * (4 - q)) := by
    field_simp; ring
  rw [h4]
  field_simp

/-- The high-throughput limit law at `σ = 1`. -/
noncomputable def neutralLimit (q : ℝ) : ℝ := (q / 2 + (1 - q) / 2 * (3 * q / (5 + q))) / (1 - q / 2)

/-- The limiting critical fidelity `(19 - √241)/6`, the smaller root of `3q² - 19q + 10`. -/
noncomputable def qNeutral : ℝ := (19 - Real.sqrt 241) / 6

lemma qNeutral_bounds : 57 / 100 < qNeutral ∧ qNeutral < 58 / 100 := by
  have h : Real.sqrt 241 ^ 2 = 241 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 241 := Real.sqrt_nonneg _
  unfold qNeutral; constructor <;> nlinarith

lemma neutralLimit_lt_iff {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    neutralLimit q < 1 / 2 ↔ q < qNeutral := by
  have h1 : 0 < 1 - q / 2 := by linarith
  have h2 : 0 < 5 + q := by linarith
  have e : neutralLimit q = 2 * q * (4 - q) / ((5 + q) * (2 - q)) := by
    unfold neutralLimit; field_simp; ring
  have h : Real.sqrt 241 ^ 2 = 241 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 241 := Real.sqrt_nonneg _
  have hs : 15 < Real.sqrt 241 := by nlinarith
  rw [e, div_lt_iff₀ (by nlinarith)]
  unfold qNeutral
  constructor
  · intro h'
    by_contra hc; have hc := not_lt.1 hc
    nlinarith [mul_nonneg (sub_nonneg.2 hc) (sub_nonneg.2 hq1)]
  · intro h'
    nlinarith [mul_pos (sub_pos.2 h') (show (0 : ℝ) < (19 + Real.sqrt 241) / 6 - q by nlinarith)]

lemma neutralLimit_gt {q : ℝ} (hq0 : qNeutral < q) (hq1 : q ≤ 1) : 1 / 2 < neutralLimit q := by
  have h := neutralLimit_lt_iff (q := q) (by linarith [qNeutral_bounds.1]) hq1
  have h2 : neutralLimit q ≠ 1 / 2 := by
    intro he
    have h1 : 0 < 1 - q / 2 := by linarith
    have h5 : 0 < 5 + q := by linarith [qNeutral_bounds.1]
    have hr : Real.sqrt 241 ^ 2 = 241 := Real.sq_sqrt (by norm_num)
    have hs0 : 0 ≤ Real.sqrt 241 := Real.sqrt_nonneg _
    have hs : 15 < Real.sqrt 241 := by nlinarith
    unfold neutralLimit at he
    rw [div_eq_iff h1.ne'] at he
    field_simp at he
    unfold qNeutral at hq0
    nlinarith [mul_pos (sub_pos.2 hq0) (show (0 : ℝ) < (19 + Real.sqrt 241) / 6 - q by nlinarith)]
  rcases lt_or_gt_of_ne h2 with h3 | h3
  · exact absurd (h.1 h3) (not_lt.2 hq0.le)
  · exact h3

lemma psiU_neutral_le {ν q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : psiU ν 1 q ≤ neutralLimit q := by
  unfold psiU lawU neutralLimit
  rw [race_neutral hq0 hq1, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left (S_le_geom ν (by linarith) (by linarith))
  have : 0 ≤ 3 * q / (5 + q) := by positivity
  nlinarith

/-- With neutral mutants the unprotected critical fidelity never drops below `(19 - √241)/6`. -/
theorem qNeutral_le_qU {ν : ℝ} (hν : 1 < ν) : qNeutral ≤ qU ν 1 := by
  obtain ⟨hlo, hhi⟩ := qNeutral_bounds
  by_contra hc; have hc := lt_of_not_ge hc
  set t := qU ν 1
  have ht0 : 1 / 2 ≤ t :=
    half_le_critical (fun q hq => psiU_le_fidelity ν 1 hq.1 hq.2) (psiU_one_gt hν 1)
  -- choose a fidelity strictly between the critical fidelity and the limit root
  have hmid : psiU ν 1 ((t + qNeutral) / 2) < 1 / 2 :=
    lt_of_le_of_lt (psiU_neutral_le (by linarith) (by linarith))
      ((neutralLimit_lt_iff (by linarith) (by linarith)).2 (by linarith))
  have := le_critical (psiU_mono_q ν 1) (psiU_one_gt hν 1) (t := (t + qNeutral) / 2)
    (by linarith) (by linarith) hmid
  have : (t + qNeutral) / 2 ≤ t := this
  linarith

/-- Theorem 3(iii): with neutral mutants the critical fidelity tends to `(19 - √241)/6` as the
throughput grows. -/
theorem tendsto_qU_neutral : Tendsto (fun ν => qU ν 1) atTop (𝓝 qNeutral) := by
  obtain ⟨hlo, hhi⟩ := qNeutral_bounds
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [eventually_gt_atTop 1] with ν hν
    exact lt_of_lt_of_le ha (qNeutral_le_qU hν)
  · set t := min ((qNeutral + b) / 2) 1
    have ht1 : t ≤ 1 := min_le_right _ _
    have htq : qNeutral < t := lt_min (by linarith) (by linarith)
    have htb : t < b := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hlim : Tendsto (fun ν => psiU ν 1 t) atTop (𝓝 (neutralLimit t)) := by
      have h := (tendsto_S_atTop (y := t / 2) (by linarith) (by linarith)).const_mul
        (t / 2 + (1 - t) / 2 * race 1 t)
      unfold neutralLimit
      rw [← race_neutral (by linarith) ht1, div_eq_mul_inv]
      exact h
    have hev := (tendsto_order.1 hlim).1 _ (neutralLimit_gt htq ht1)
    filter_upwards [hev] with ν hν
    exact lt_of_le_of_lt (critical_le (by linarith) ht1 hν) htb

end GeneticTakeoverProof
