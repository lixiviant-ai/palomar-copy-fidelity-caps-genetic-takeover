module

public import GeneticTakeoverProof.Floor

/-!
# One-sided limits of the long-template series at rational throughput (development file)

Theorem 2: at `x = p/d` the one-sided limits `S(x^±, y)` are the block sums `Sm`, `Sp`.
-/

@[expose] public section

open Finset Filter Topology Set

namespace GeneticTakeoverProof

open GeneticTakeover

lemma weight_eventually_left {p d : ℕ} (hp : 0 < p) (hd : 0 < d) (j : ℕ) :
    ∀ᶠ x in 𝓝[<] ((p : ℝ) / d), weight x j = (1 / 2 : ℝ) ^ Dminus p d j := by
  set a : ℝ := (p : ℝ) / d with ha
  have ha0 : 0 < a := by positivity
  set N := Dminus p d j with hNdef
  have hN : (j : ℝ) < ((N + 1 : ℕ) : ℝ) * a := by
    by_contra hc
    have hmem : N + 1 ∈ ({g : ℕ | 1 ≤ g ∧ (g : ℝ) * a ≤ j} : Set ℕ) :=
      ⟨by omega, le_of_not_gt hc⟩
    rw [ha, set_atMost_rat hp hd] at hmem
    simp at hmem
    exact absurd hmem (lt_irrefl _)
  have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hb : (j : ℝ) / ((N + 1 : ℕ) : ℝ) < a := by rw [div_lt_iff₀ hN1]; linarith
  filter_upwards [Ioo_mem_nhdsLT hb] with x hx
  have hx0 : 0 < x := lt_of_le_of_lt (by positivity) hx.1
  apply le_antisymm
  · calc weight x j ≤ (1 / 2 : ℝ) ^ divBefore x j := weight_le_pow x j
      _ ≤ (1 / 2 : ℝ) ^ divAtMost a j :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (divAtMost_le_divBefore hx0 hx.2 j)
      _ = (1 / 2 : ℝ) ^ N := by rw [ha, divAtMost_rat hp hd]
  · have hle : divAtMost x j ≤ N := by
      have hsub : {g : ℕ | 1 ≤ g ∧ (g : ℝ) * x ≤ j} ⊆ ↑(Finset.Icc 1 N) := by
        intro g ⟨hg1, hgx⟩
        simp only [Finset.coe_Icc, Set.mem_Icc]
        refine ⟨hg1, ?_⟩
        by_contra hc
        have hg : ((N + 1 : ℕ) : ℝ) ≤ g := by exact_mod_cast (by omega : N + 1 ≤ g)
        have h1 : (j : ℝ) < ((N + 1 : ℕ) : ℝ) * x := by
          have := hx.1; rw [div_lt_iff₀ hN1] at this; linarith
        nlinarith
      unfold divAtMost
      calc Set.ncard {g : ℕ | 1 ≤ g ∧ (g : ℝ) * x ≤ j} ≤ Set.ncard (↑(Finset.Icc 1 N) : Set ℕ) :=
            Set.ncard_le_ncard hsub (Finset.finite_toSet _)
        _ = N := by rw [Set.ncard_coe_finset, Nat.card_Icc]; omega
    calc (1 / 2 : ℝ) ^ N ≤ (1 / 2 : ℝ) ^ divAtMost x j :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
      _ ≤ weight x j := pow_atMost_le_weight hx0 j

lemma weight_eventually_right {p d : ℕ} (hp : 0 < p) (hd : 0 < d) (j : ℕ) :
    ∀ᶠ x in 𝓝[>] ((p : ℝ) / d), weight x j = (1 / 2 : ℝ) ^ Dplus p d j := by
  set a : ℝ := (p : ℝ) / d with ha
  have ha0 : 0 < a := by positivity
  set N := Dplus p d j with hNdef
  -- a right neighbourhood on which the first `N` divisions still precede completion `j`
  have hev : ∀ᶠ x in 𝓝[>] a, N ≤ divBefore x j := by
    rcases Nat.eq_zero_or_pos N with h0 | hNpos
    · exact Eventually.of_forall fun x => by rw [h0]; exact Nat.zero_le _
    · have hNa : ((N : ℕ) : ℝ) * a < j := by
        have hmem : N ∈ ({g : ℕ | 1 ≤ g ∧ (g : ℝ) * a < j} : Set ℕ) := by
          rw [ha, set_before_rat hp hd]; simp; omega
        exact hmem.2
      have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
      have hc : a < (j : ℝ) / N := by rw [lt_div_iff₀ hNR]; linarith
      filter_upwards [Ioo_mem_nhdsGT hc] with x hx
      have hx0 : 0 < x := ha0.trans hx.1
      have hsub : (↑(Finset.Icc 1 N) : Set ℕ) ⊆ {g : ℕ | 1 ≤ g ∧ (g : ℝ) * x < j} := by
        intro g hg
        simp only [Finset.coe_Icc, Set.mem_Icc] at hg
        refine ⟨hg.1, ?_⟩
        have hgN : (g : ℝ) ≤ N := by exact_mod_cast hg.2
        have h1 : (N : ℝ) * x < j := by
          have := hx.2; rw [lt_div_iff₀ hNR] at this; linarith
        nlinarith
      unfold divBefore
      calc N = Set.ncard (↑(Finset.Icc 1 N) : Set ℕ) := by
            rw [Set.ncard_coe_finset, Nat.card_Icc]; omega
        _ ≤ _ := Set.ncard_le_ncard hsub (finite_before hx0 j)
  filter_upwards [hev, self_mem_nhdsWithin] with x hNx hx
  have hx : a < x := hx
  have hx0 : 0 < x := ha0.trans hx
  apply le_antisymm
  · calc weight x j ≤ (1 / 2 : ℝ) ^ divBefore x j := weight_le_pow x j
      _ ≤ (1 / 2 : ℝ) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hNx
  · calc (1 / 2 : ℝ) ^ N = (1 / 2 : ℝ) ^ divBefore a j := by rw [ha, divBefore_rat hp hd]
      _ ≤ (1 / 2 : ℝ) ^ divAtMost x j :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (divAtMost_le_divBefore ha0 hx j)
      _ ≤ weight x j := pow_atMost_le_weight hx0 j

/-- Theorem 2: just below `p/d` the series tends to the block sum `S(x^-, y)`. -/
theorem tendsto_S_left {p d : ℕ} (hp : 0 < p) (hd : 0 < d) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    Tendsto (fun x => S x y) (𝓝[<] ((p : ℝ) / d)) (𝓝 (Sm p d y)) := by
  have hsm := tsum_periodic (D := Dminus p d) hp (fun j => Dminus_periodic p d (j + 1) hp) hy0 hy1
  unfold Sm; rw [← hsm]
  unfold S
  apply tendsto_tsum_of_dominated_convergence (bound := fun j => y ^ j)
    (summable_geometric_of_lt_one hy0 hy1)
  · intro j
    apply tendsto_const_nhds.congr'
    filter_upwards [weight_eventually_left hp hd (j + 1)] with x hx
    rw [hx]
  · refine Eventually.of_forall fun x j => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hy0 j) (weight_nonneg x _))]
    exact mul_le_of_le_one_right (pow_nonneg hy0 j) (weight_le_one x _)

/-- Theorem 2: just above `p/d` the series tends to the block sum `S(x^+, y)`. -/
theorem tendsto_S_right {p d : ℕ} (hp : 0 < p) (hd : 0 < d) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    Tendsto (fun x => S x y) (𝓝[>] ((p : ℝ) / d)) (𝓝 (Sp p d y)) := by
  have hsp := tsum_periodic (D := Dplus p d) hp
    (fun j => Dplus_periodic p d (j + 1) hp hd (by omega)) hy0 hy1
  unfold Sp; rw [← hsp]
  unfold S
  apply tendsto_tsum_of_dominated_convergence (bound := fun j => y ^ j)
    (summable_geometric_of_lt_one hy0 hy1)
  · intro j
    apply tendsto_const_nhds.congr'
    filter_upwards [weight_eventually_right hp hd (j + 1)] with x hx
    rw [hx]
  · refine Eventually.of_forall fun x j => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hy0 j) (weight_nonneg x _))]
    exact mul_le_of_le_one_right (pow_nonneg hy0 j) (weight_le_one x _)

end GeneticTakeoverProof
