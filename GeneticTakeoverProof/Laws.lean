module

public import GeneticTakeoverProof.Defs

/-!
# Long-template laws of the two-position race (development file for the Palomar package)

`divBefore x j = #{g ≥ 1 : g x < j}` counts compositional divisions (at times `1, 2, …`) strictly
before the master's `j`th completion (at time `j/x`); a coincidence `g x = j` is a tie, decided
by a fair coin. `weight x j = E 2^{-Δ_j}` and `S x y = Σ_{j ≥ 1} y^{j-1} weight x j`.
-/

@[expose] public section

open Finset Filter Topology

namespace GeneticTakeoverProof

open GeneticTakeover

/-! ### Counting -/

/-- Divisions at or before the `j`th completion. -/
noncomputable def divAtMost (x : ℝ) (j : ℕ) : ℕ :=
  Set.ncard {g : ℕ | 1 ≤ g ∧ (g : ℝ) * x ≤ j}

lemma finite_atMost {x : ℝ} (hx : 0 < x) (j : ℕ) :
    {g : ℕ | 1 ≤ g ∧ (g : ℝ) * x ≤ j}.Finite := by
  apply (Set.finite_Iic (⌈(j : ℝ) / x⌉₊)).subset
  intro g hg
  simp only [Set.mem_ofPred_eq] at hg
  simp only [Set.mem_Iic]
  have h1 : (g : ℝ) ≤ j / x := by rw [le_div_iff₀ hx]; exact hg.2
  exact_mod_cast h1.trans (Nat.le_ceil _)

lemma finite_before {x : ℝ} (hx : 0 < x) (j : ℕ) :
    {g : ℕ | 1 ≤ g ∧ (g : ℝ) * x < j}.Finite :=
  (finite_atMost hx j).subset fun _ hg => ⟨hg.1, hg.2.le⟩

lemma divBefore_le_divAtMost {x : ℝ} (hx : 0 < x) (j : ℕ) : divBefore x j ≤ divAtMost x j :=
  Set.ncard_le_ncard (fun _ hg => ⟨hg.1, hg.2.le⟩) (finite_atMost hx j)

/-- A tie adds one to the count. -/
lemma divBefore_succ_le_of_tie {x : ℝ} (hx : 0 < x) {j : ℕ} (ht : Tie x j) :
    divBefore x j + 1 ≤ divAtMost x j := by
  obtain ⟨g0, hg1, hg0⟩ := ht
  have hnot : g0 ∉ {g : ℕ | 1 ≤ g ∧ (g : ℝ) * x < j} := by
    simp only [Set.mem_ofPred_eq, not_and, not_lt]; intro _; exact hg0.symm.le
  unfold divBefore divAtMost
  rw [← Set.ncard_insert_of_notMem hnot (finite_before hx j)]
  apply Set.ncard_le_ncard _ (finite_atMost hx j)
  intro g hg
  rcases hg with rfl | hg
  · exact ⟨hg1, hg0.le⟩
  · exact ⟨hg.1, hg.2.le⟩

/-- Larger throughput, fewer divisions: `g x' ≤ j` forces `g x < j` when `x < x'`. -/
lemma divAtMost_le_divBefore {x x' : ℝ} (hx : 0 < x) (hxx : x < x') (j : ℕ) :
    divAtMost x' j ≤ divBefore x j := by
  apply Set.ncard_le_ncard _ (finite_before hx j)
  intro g ⟨hg1, hg⟩
  refine ⟨hg1, lt_of_lt_of_le ?_ hg⟩
  have : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  nlinarith

/-! ### Weights -/

lemma weight_nonneg (x : ℝ) (j : ℕ) : 0 ≤ weight x j := by
  unfold weight; split_ifs <;> positivity

lemma weight_le_pow (x : ℝ) (j : ℕ) : weight x j ≤ (1 / 2 : ℝ) ^ divBefore x j := by
  unfold weight
  have h : (0 : ℝ) ≤ (1 / 2) ^ divBefore x j := by positivity
  split_ifs <;> nlinarith

lemma weight_le_one (x : ℝ) (j : ℕ) : weight x j ≤ 1 :=
  (weight_le_pow x j).trans (pow_le_one₀ (by norm_num) (by norm_num))

lemma pow_atMost_le_weight {x : ℝ} (hx : 0 < x) (j : ℕ) :
    (1 / 2 : ℝ) ^ divAtMost x j ≤ weight x j := by
  unfold weight
  split_ifs with ht
  · have h := divBefore_succ_le_of_tie hx ht
    calc (1 / 2 : ℝ) ^ divAtMost x j ≤ (1 / 2) ^ (divBefore x j + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) h
      _ = (1 / 2) ^ divBefore x j * (1 / 2) := pow_succ _ _
      _ ≤ (1 / 2) ^ divBefore x j * (3 / 4) := by
          apply mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  · rw [mul_one]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (divBefore_le_divAtMost hx j)

/-- The weights are nondecreasing in the throughput. -/
lemma weight_mono {x x' : ℝ} (hx : 0 < x) (hxx : x ≤ x') (j : ℕ) : weight x j ≤ weight x' j := by
  rcases hxx.lt_or_eq with h | rfl
  · calc weight x j ≤ (1 / 2 : ℝ) ^ divBefore x j := weight_le_pow x j
      _ ≤ (1 / 2) ^ divAtMost x' j :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (divAtMost_le_divBefore hx h j)
      _ ≤ weight x' j := pow_atMost_le_weight (hx.trans h) j
  · exact le_rfl

/-! ### Summability and monotonicity of `S` -/

lemma summable_S_terms (x : ℝ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    Summable (fun j : ℕ => y ^ j * weight x (j + 1)) := by
  apply Summable.of_nonneg_of_le (fun j => mul_nonneg (pow_nonneg hy0 j) (weight_nonneg x _))
    (fun j => ?_) (summable_geometric_of_lt_one hy0 hy1)
  calc y ^ j * weight x (j + 1) ≤ y ^ j * 1 :=
        mul_le_mul_of_nonneg_left (weight_le_one x _) (pow_nonneg hy0 j)
    _ = y ^ j := mul_one _

lemma S_nonneg (x : ℝ) {y : ℝ} (hy0 : 0 ≤ y) : 0 ≤ S x y :=
  tsum_nonneg fun j => mul_nonneg (pow_nonneg hy0 j) (weight_nonneg x _)

lemma S_le_geom (x : ℝ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) : S x y ≤ (1 - y)⁻¹ := by
  rw [← tsum_geometric_of_lt_one hy0 hy1]
  apply Summable.tsum_le_tsum (fun j => ?_) (summable_S_terms x hy0 hy1)
    (summable_geometric_of_lt_one hy0 hy1)
  calc y ^ j * weight x (j + 1) ≤ y ^ j * 1 :=
        mul_le_mul_of_nonneg_left (weight_le_one x _) (pow_nonneg hy0 j)
    _ = y ^ j := mul_one _

/-- `S` is nondecreasing in the throughput. -/
lemma S_mono_x {x x' : ℝ} (hx : 0 < x) (hxx : x ≤ x') {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    S x y ≤ S x' y :=
  Summable.tsum_le_tsum (fun j => mul_le_mul_of_nonneg_left (weight_mono hx hxx _)
    (pow_nonneg hy0 j)) (summable_S_terms x hy0 hy1) (summable_S_terms x' hy0 hy1)

/-- `S` is nondecreasing in `y`. -/
lemma S_mono_y (x : ℝ) {y y' : ℝ} (hy0 : 0 ≤ y) (hyy : y ≤ y') (hy1 : y' < 1) :
    S x y ≤ S x y' :=
  Summable.tsum_le_tsum (fun j => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hy0 hyy j) (weight_nonneg x _))
    (summable_S_terms x hy0 (hyy.trans_lt hy1)) (summable_S_terms x (hy0.trans hyy) hy1)

/-! ### Rational throughputs: exact counts and periodic blocks -/

lemma set_before_rat {p d j : ℕ} (hp : 0 < p) (hd : 0 < d) :
    {g : ℕ | 1 ≤ g ∧ (g : ℝ) * ((p : ℝ) / d) < j} = ↑(Finset.Icc 1 (Dplus p d j)) := by
  ext g
  simp only [Set.mem_ofPred_eq, Finset.coe_Icc, Set.mem_Icc, Dplus]
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have key : (g : ℝ) * ((p : ℝ) / d) < j ↔ g * p < j * d := by
    rw [← mul_div_assoc, div_lt_iff₀ hdR]; exact_mod_cast Iff.rfl
  rw [key, Nat.le_div_iff_mul_le hp]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have : 1 ≤ j * d := by
      rcases Nat.eq_zero_or_pos (j * d) with h | h
      · rw [h] at h2; have : 1 ≤ g * p := Nat.one_le_iff_ne_zero.mpr
          (Nat.mul_ne_zero (by omega) (by omega)); omega
      · exact h
    omega

lemma set_atMost_rat {p d j : ℕ} (hp : 0 < p) (hd : 0 < d) :
    {g : ℕ | 1 ≤ g ∧ (g : ℝ) * ((p : ℝ) / d) ≤ j} = ↑(Finset.Icc 1 (Dminus p d j)) := by
  ext g
  simp only [Set.mem_ofPred_eq, Finset.coe_Icc, Set.mem_Icc, Dminus]
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have key : (g : ℝ) * ((p : ℝ) / d) ≤ j ↔ g * p ≤ j * d := by
    rw [← mul_div_assoc, div_le_iff₀ hdR]; exact_mod_cast Iff.rfl
  rw [key, Nat.le_div_iff_mul_le hp]

lemma divBefore_rat {p d : ℕ} (hp : 0 < p) (hd : 0 < d) (j : ℕ) :
    divBefore ((p : ℝ) / d) j = Dplus p d j := by
  unfold divBefore; rw [set_before_rat hp hd, Set.ncard_coe_finset, Nat.card_Icc]; omega

lemma divAtMost_rat {p d : ℕ} (hp : 0 < p) (hd : 0 < d) (j : ℕ) :
    divAtMost ((p : ℝ) / d) j = Dminus p d j := by
  unfold divAtMost; rw [set_atMost_rat hp hd, Set.ncard_coe_finset, Nat.card_Icc]; omega

lemma tie_rat_iff {p d : ℕ} (_hp : 0 < p) (hd : 0 < d) {j : ℕ} (hj : 1 ≤ j) :
    Tie ((p : ℝ) / d) j ↔ p ∣ j * d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  constructor
  · rintro ⟨g, -, hg⟩
    rw [← mul_div_assoc, div_eq_iff hdR.ne'] at hg
    have : g * p = j * d := by exact_mod_cast hg
    exact ⟨g, by rw [← this, mul_comm]⟩
  · rintro ⟨g, hg⟩
    have hjd : 1 ≤ j * d := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    refine ⟨g, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos g with h | h
      · rw [h, mul_zero] at hg; omega
      · exact h
    · rw [← mul_div_assoc, div_eq_iff hdR.ne']
      exact_mod_cast (by rw [hg, mul_comm] : g * p = j * d)

/-- At a coincidence the inclusive count exceeds the strict one by exactly one. -/
lemma Dminus_eq {p d j : ℕ} (_hp : 0 < p) (hd : 0 < d) (hj : 1 ≤ j) :
    Dminus p d j = Dplus p d j + (if p ∣ j * d then 1 else 0) := by
  unfold Dminus Dplus
  have hjd : 1 ≤ j * d := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have := Nat.succ_div (a := j * d - 1) (b := p)
  rw [show j * d - 1 + 1 = j * d by omega] at this
  rw [this]

lemma weight_rat {p d : ℕ} (hp : 0 < p) (hd : 0 < d) {j : ℕ} (hj : 1 ≤ j) :
    weight ((p : ℝ) / d) j = ((1 / 2 : ℝ) ^ Dminus p d j + (1 / 2 : ℝ) ^ Dplus p d j) / 2 := by
  unfold weight
  rw [divBefore_rat hp hd, Dminus_eq hp hd hj]
  by_cases h : p ∣ j * d
  · rw [ite_eq_left ((tie_rat_iff hp hd hj).mpr h), ite_eq_left h, pow_succ]; ring
  · rw [ite_eq_right (fun ht => h ((tie_rat_iff hp hd hj).mp ht)), ite_eq_right h, add_zero]; ring

lemma Dminus_periodic (p d j : ℕ) (hp : 0 < p) : Dminus p d (j + p) = Dminus p d j + d := by
  unfold Dminus
  rw [add_mul, show p * d = d * p by ring, ← Nat.add_mul_div_right _ _ hp]

lemma Dplus_periodic (p d j : ℕ) (hp : 0 < p) (hd : 0 < d) (hj : 1 ≤ j) :
    Dplus p d (j + p) = Dplus p d j + d := by
  unfold Dplus
  have hjd : 1 ≤ j * d := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  rw [show (j + p) * d - 1 = (j * d - 1) + d * p by rw [add_mul, Nat.mul_comm p d]; omega,
    Nat.add_mul_div_right _ _ hp]

/-- Series with dyadic weights and geometric ratio `y < 1` converge. -/
lemma summable_half (D : ℕ → ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    Summable (fun j : ℕ => y ^ j * (1 / 2 : ℝ) ^ D (j + 1)) :=
  Summable.of_nonneg_of_le (fun j => mul_nonneg (pow_nonneg hy0 j) (by positivity))
    (fun j => mul_le_of_le_one_right (pow_nonneg hy0 j) (pow_le_one₀ (by norm_num) (by norm_num)))
    (summable_geometric_of_lt_one hy0 hy1)

/-- A series whose exponents grow by `d` every `p` terms sums block by block. -/
lemma tsum_periodic {D : ℕ → ℕ} {p d : ℕ} (hp : 0 < p) (hD : ∀ j, D (j + 1 + p) = D (j + 1) + d)
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    ∑' j : ℕ, y ^ j * (1 / 2 : ℝ) ^ D (j + 1) = blockS D p d y := by
  set f : ℕ → ℝ := fun j => y ^ j * (1 / 2 : ℝ) ^ D (j + 1) with hf
  have hsum : Summable f := by
    apply Summable.of_nonneg_of_le (fun j => mul_nonneg (pow_nonneg hy0 j) (by positivity)) (fun j => ?_)
      (summable_geometric_of_lt_one hy0 hy1)
    calc f j ≤ y ^ j * 1 := mul_le_mul_of_nonneg_left
          (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)) (pow_nonneg hy0 j)
      _ = y ^ j := mul_one _
  set c : ℝ := y ^ p * (1 / 2 : ℝ) ^ d with hc
  have hc1 : c < 1 := by
    have h1 : y ^ p < 1 := pow_lt_one₀ hy0 hy1 hp.ne'
    have h2 : (1 / 2 : ℝ) ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc c ≤ y ^ p * 1 := mul_le_mul_of_nonneg_left h2 (pow_nonneg hy0 p)
      _ < 1 := by rw [mul_one]; exact h1
  have hshift : ∀ j, f (j + p) = c * f j := by
    intro j
    simp only [hf, hc]
    rw [show j + p + 1 = j + 1 + p by ring, hD j, pow_add, pow_add]; ring
  have hsplit := (hsum.sum_add_tsum_nat_add p).symm
  have htail : ∑' j, f (j + p) = c * ∑' j, f j := by
    simp_rw [hshift]; exact tsum_mul_left
  rw [htail] at hsplit
  unfold blockS
  rw [eq_div_iff (by linarith)]
  linarith [hsplit]

lemma S_rat {p d : ℕ} (hp : 0 < p) (hd : 0 < d) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    S ((p : ℝ) / d) y = St p d y := by
  have hsm := tsum_periodic (D := Dminus p d) hp (fun j => Dminus_periodic p d (j + 1) hp) hy0 hy1
  have hsp := tsum_periodic (D := Dplus p d) hp
    (fun j => Dplus_periodic p d (j + 1) hp hd (by omega)) hy0 hy1
  have hs1 : Summable (fun j : ℕ => y ^ j * (1 / 2 : ℝ) ^ Dminus p d (j + 1)) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (pow_nonneg hy0 j) (by positivity))
      (fun j => mul_le_of_le_one_right (pow_nonneg hy0 j) (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)))
      (summable_geometric_of_lt_one hy0 hy1)
  have hs2 : Summable (fun j : ℕ => y ^ j * (1 / 2 : ℝ) ^ Dplus p d (j + 1)) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (pow_nonneg hy0 j) (by positivity))
      (fun j => mul_le_of_le_one_right (pow_nonneg hy0 j) (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)))
      (summable_geometric_of_lt_one hy0 hy1)
  unfold S St Sm Sp
  rw [← hsm, ← hsp, ← hs1.tsum_add hs2, ← tsum_div_const]
  congr 1; funext j
  rw [weight_rat hp hd (by omega)]; ring

/-- Just above `p/d` the weights are at least the right-limit weights. -/
lemma S_ge_Sp {p d : ℕ} (hp : 0 < p) (hd : 0 < d) {x : ℝ} (hx : (p : ℝ) / d < x)
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) : Sp p d y ≤ S x y := by
  have ha : (0 : ℝ) < (p : ℝ) / d := by positivity
  have hsp := tsum_periodic (D := Dplus p d) hp
    (fun j => Dplus_periodic p d (j + 1) hp hd (by omega)) hy0 hy1
  unfold Sp; rw [← hsp]
  apply Summable.tsum_le_tsum (fun j => ?_) (summable_half _ hy0 hy1) (summable_S_terms x hy0 hy1)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hy0 j)
  calc (1 / 2 : ℝ) ^ Dplus p d (j + 1) = (1 / 2) ^ divBefore ((p : ℝ) / d) (j + 1) := by
        rw [divBefore_rat hp hd]
    _ ≤ (1 / 2) ^ divAtMost x (j + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (divAtMost_le_divBefore ha hx _)
    _ ≤ weight x (j + 1) := pow_atMost_le_weight (ha.trans hx) _

/-- Just below `p/d` the weights are at most the left-limit weights. -/
lemma S_le_Sm {p d : ℕ} (hp : 0 < p) (hd : 0 < d) {x : ℝ} (hx0 : 0 < x) (hx : x < (p : ℝ) / d)
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) : S x y ≤ Sm p d y := by
  have hsm := tsum_periodic (D := Dminus p d) hp (fun j => Dminus_periodic p d (j + 1) hp) hy0 hy1
  unfold Sm; rw [← hsm]
  apply Summable.tsum_le_tsum (fun j => ?_) (summable_S_terms x hy0 hy1) (summable_half _ hy0 hy1)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hy0 j)
  calc weight x (j + 1) ≤ (1 / 2) ^ divBefore x (j + 1) := weight_le_pow x _
    _ ≤ (1 / 2) ^ divAtMost ((p : ℝ) / d) (j + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (divAtMost_le_divBefore hx0 hx _)
    _ = (1 / 2 : ℝ) ^ Dminus p d (j + 1) := by rw [divAtMost_rat hp hd]

/-! ### More on weights -/

lemma weight_pos (x : ℝ) (j : ℕ) : 0 < weight x j := by
  unfold weight; split_ifs <;> positivity

lemma weight_one {x : ℝ} (hx : 1 < x) : weight x 1 = 1 := by
  have hset : {g : ℕ | 1 ≤ g ∧ (g : ℝ) * x < ((1 : ℕ) : ℝ)} = ∅ := by
    ext g; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
    intro hg; have : (1 : ℝ) ≤ g := by exact_mod_cast hg
    push_cast; nlinarith
  have hnt : ¬ Tie x 1 := by
    rintro ⟨g, hg, he⟩; have : (1 : ℝ) ≤ g := by exact_mod_cast hg
    push_cast at he; nlinarith
  unfold weight divBefore; rw [hset, Set.ncard_empty, ite_eq_right hnt]; norm_num

/-- The weights are nonincreasing along the attempts. -/
lemma weight_succ_le {x : ℝ} (hx : 0 < x) (j : ℕ) : weight x (j + 1) ≤ weight x j := by
  have h : divAtMost x j ≤ divBefore x (j + 1) := by
    apply Set.ncard_le_ncard _ (finite_before hx (j + 1))
    intro g ⟨hg1, hg⟩; refine ⟨hg1, lt_of_le_of_lt hg ?_⟩; push_cast; linarith
  calc weight x (j + 1) ≤ (1 / 2 : ℝ) ^ divBefore x (j + 1) := weight_le_pow x _
    _ ≤ (1 / 2) ^ divAtMost x j := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
    _ ≤ weight x j := pow_atMost_le_weight hx j

lemma one_lt_S {x : ℝ} (hx : 1 < x) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) : 1 < S x y := by
  have hs := summable_S_terms x hy0.le hy1
  unfold S
  rw [hs.tsum_eq_zero_add]
  simp only [pow_zero, one_mul, zero_add, weight_one hx]
  have h1 : 0 < y ^ (0 + 1) * weight x (0 + 1 + 1) := by
    have := weight_pos x (0 + 1 + 1); positivity
  have h2 : y ^ (0 + 1) * weight x (0 + 1 + 1) ≤ ∑' j : ℕ, y ^ (j + 1) * weight x (j + 1 + 1) :=
    (hs.comp_injective (add_left_injective 1)).le_tsum 0
      (fun j _ => mul_nonneg (pow_nonneg hy0.le _) (weight_nonneg x _))
  linarith

/-! ### The laws -/

/-! ### Bounds and monotonicity of the race -/

lemma S_half_le {x q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : S x (q / 2) * (2 - q) ≤ 2 := by
  have h := S_le_geom x (y := q / 2) (by linarith) (by linarith)
  have e : (1 - q / 2)⁻¹ = 2 / (2 - q) := by field_simp
  rw [e, le_div_iff₀ (by linarith)] at h; exact h

lemma race_den_pos {σ q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 < 1 - (1 - q) * S σ (q / 2) / 2 := by
  have hA := S_half_le (x := σ) hq0 hq1
  have hA0 := S_nonneg σ (y := q / 2) (by linarith)
  nlinarith

lemma race_nonneg {σ q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : 0 ≤ race σ q :=
  div_nonneg (mul_nonneg (by linarith) (S_nonneg σ (by linarith))) (race_den_pos hq0 hq1).le

/-- The race is never won with probability above the fidelity. -/
lemma race_le {σ q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : race σ q ≤ q := by
  unfold race
  rw [div_le_iff₀ (race_den_pos hq0 hq1)]
  have hA := S_half_le (x := σ) hq0 hq1
  nlinarith

lemma race_eq (σ q : ℝ) :
    race σ q = q * S σ (q / 2) / (2 - (1 - q) * S σ (q / 2)) := by
  unfold race
  rw [show 1 - (1 - q) * S σ (q / 2) / 2 = (2 - (1 - q) * S σ (q / 2)) / 2 by ring]
  rw [div_div_eq_mul_div]; ring

/-- `Ξ(q, A) = qA/(2 - (1-q)A)` is nondecreasing in both arguments on the admissible range. -/
lemma xi_mono {q q' A A' : ℝ} (hq0 : 0 ≤ q) (hqq : q ≤ q') (hq1 : q' ≤ 1) (hA0 : 0 ≤ A)
    (hAA : A ≤ A') (hA : A * (2 - q) ≤ 2) (hA' : A' * (2 - q') ≤ 2) :
    q * A / (2 - (1 - q) * A) ≤ q' * A' / (2 - (1 - q') * A') := by
  have hq'0 : 0 ≤ q' := hq0.trans hqq
  have hA'0 : 0 ≤ A' := hA0.trans hAA
  have hd1 : 0 < 2 - (1 - q) * A := by nlinarith [mul_nonneg hq0 hA0]
  have hd2 : 0 < 2 - (1 - q') * A' := by nlinarith [mul_nonneg hq'0 hA'0]
  have hA2 : A' ≤ 2 := by nlinarith
  rw [div_le_div_iff₀ hd1 hd2]
  nlinarith [mul_nonneg hq'0 (sub_nonneg.2 hAA),
    mul_nonneg (mul_nonneg hA0 (sub_nonneg.2 hqq)) (sub_nonneg.2 hA2)]

lemma race_mono_q (σ : ℝ) {q q' : ℝ} (hq0 : 0 ≤ q) (hqq : q ≤ q') (hq1 : q' ≤ 1) :
    race σ q ≤ race σ q' := by
  rw [race_eq, race_eq]
  exact xi_mono hq0 hqq hq1 (S_nonneg σ (by linarith))
    (S_mono_y σ (by linarith) (by linarith) (by linarith)) (S_half_le hq0 (hqq.trans hq1))
    (S_half_le (hq0.trans hqq) hq1)

lemma race_mono_sigma {σ σ' : ℝ} (hσ : 0 < σ) (hσσ : σ ≤ σ') {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    race σ q ≤ race σ' q := by
  rw [race_eq, race_eq]
  exact xi_mono hq0 le_rfl hq1 (S_nonneg σ (by linarith))
    (S_mono_x hσ hσσ (by linarith) (by linarith)) (S_half_le hq0 hq1) (S_half_le hq0 hq1)

/-! ### Monotonicity of the laws -/

lemma lawU_mono {ν q q' Ξ Ξ' : ℝ} (hq0 : 0 ≤ q) (hqq : q ≤ q') (hq1 : q' ≤ 1)
    (hΞ0 : 0 ≤ Ξ) (hΞΞ : Ξ ≤ Ξ') (hΞ1 : Ξ ≤ 1) : lawU ν Ξ q ≤ lawU ν Ξ' q' := by
  unfold lawU
  have hu : q / 2 + (1 - q) / 2 * Ξ ≤ q' / 2 + (1 - q') / 2 * Ξ' := by
    nlinarith [mul_nonneg (sub_nonneg.2 hqq) (sub_nonneg.2 hΞ1),
      mul_nonneg (sub_nonneg.2 hq1) (sub_nonneg.2 hΞΞ)]
  have hu0 : 0 ≤ q / 2 + (1 - q) / 2 * Ξ := by nlinarith
  exact mul_le_mul hu (S_mono_y ν (by linarith) (by linarith) (by linarith))
    (S_nonneg ν (by linarith)) (hu0.trans hu)

lemma psiU_mono_q (ν σ : ℝ) : MonotoneOn (psiU ν σ) (Set.Icc 0 1) := by
  intro q hq q' hq' hqq
  exact lawU_mono hq.1 hqq hq'.2 (race_nonneg hq.1 hq.2) (race_mono_q σ hq.1 hqq hq'.2)
    ((race_le hq.1 hq.2).trans hq.2)

lemma psiUInert_mono_q (ν : ℝ) : MonotoneOn (psiUInert ν) (Set.Icc 0 1) := by
  intro q hq q' hq' hqq
  exact lawU_mono hq.1 hqq hq'.2 hq.1 hqq hq.2

lemma psiU_le_inert (ν σ : ℝ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    psiU ν σ q ≤ psiUInert ν q :=
  lawU_mono hq0 le_rfl hq1 (race_nonneg hq0 hq1) (race_le hq0 hq1) ((race_le hq0 hq1).trans hq1)

lemma psiU_mono_sigma (ν : ℝ) {σ σ' : ℝ} (hσ : 0 < σ) (hσσ : σ ≤ σ') {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) : psiU ν σ q ≤ psiU ν σ' q :=
  lawU_mono hq0 le_rfl hq1 (race_nonneg hq0 hq1) (race_mono_sigma hσ hσσ hq0 hq1)
    ((race_le hq0 hq1).trans hq1)

/-- The fidelity floor for the long-template law: `Ψ_* ≤ q`. -/
lemma lawU_le {ν q Ξ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hΞ0 : 0 ≤ Ξ) (hΞ : Ξ ≤ q) :
    lawU ν Ξ q ≤ q := by
  unfold lawU
  have hS := S_half_le (x := ν) hq0 hq1
  have hS0 := S_nonneg ν (y := q / 2) (by linarith)
  have hu : q / 2 + (1 - q) / 2 * Ξ ≤ q * (2 - q) / 2 := by nlinarith
  have hu0 : 0 ≤ q / 2 + (1 - q) / 2 * Ξ := by nlinarith
  calc (q / 2 + (1 - q) / 2 * Ξ) * S ν (q / 2) ≤ q * (2 - q) / 2 * S ν (q / 2) :=
        mul_le_mul_of_nonneg_right hu hS0
    _ = q / 2 * (S ν (q / 2) * (2 - q)) := by ring
    _ ≤ q / 2 * 2 := mul_le_mul_of_nonneg_left hS (by linarith)
    _ = q := by ring

theorem psiU_le_fidelity (ν σ : ℝ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : psiU ν σ q ≤ q :=
  lawU_le hq0 hq1 (race_nonneg hq0 hq1) (race_le hq0 hq1)

theorem psiUInert_le_fidelity (ν : ℝ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : psiUInert ν q ≤ q :=
  lawU_le hq0 hq1 hq0 le_rfl

lemma psiU_mono_nu {ν ν' : ℝ} (hν : 0 < ν) (hνν : ν ≤ ν') (σ : ℝ) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) : psiU ν σ q ≤ psiU ν' σ q := by
  unfold psiU lawU
  have hu0 : 0 ≤ q / 2 + (1 - q) / 2 * race σ q := by
    have := race_nonneg (σ := σ) hq0 hq1; nlinarith
  exact mul_le_mul_of_nonneg_left (S_mono_x hν hνν (by linarith) (by linarith)) hu0

/-- Summation by parts: `(1-r) Σ r^j a_j = a_0 - Σ r^{j+1} (a_j - a_{j+1})`. -/
lemma abel_geom {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    (1 - r) * ∑' j, r ^ j * a j = a 0 - ∑' j, r ^ (j + 1) * (a j - a (j + 1)) := by
  have hb : ∀ j, r ^ j * a j ≤ r ^ j := fun j => mul_le_of_le_one_right (pow_nonneg hr0 j) (ha1 j)
  have hs : Summable (fun j => r ^ j * a j) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (pow_nonneg hr0 j) (ha0 j)) hb
      (summable_geometric_of_lt_one hr0 hr1)
  have hs1 : Summable (fun j => r ^ (j + 1) * a (j + 1)) := hs.comp_injective (add_left_injective 1)
  have hs2 : Summable (fun j => r ^ (j + 1) * a j) := by
    have := hs.mul_left r; convert this using 2 with j; ring
  have e1 := hs.tsum_eq_zero_add
  have e2 : ∑' j, r ^ (j + 1) * a j = r * ∑' j, r ^ j * a j := by
    rw [← tsum_mul_left]; congr 1; funext j; ring
  have e3 : ∑' j, r ^ (j + 1) * (a j - a (j + 1))
      = ∑' j, r ^ (j + 1) * a j - ∑' j, r ^ (j + 1) * a (j + 1) := by
    rw [← hs2.tsum_sub hs1]; congr 1; funext j; ring
  simp only [pow_zero, one_mul] at e1
  rw [e3, e2]
  linarith [e1]

lemma psiP_eq_abel {ν : ℝ} (_hν : 0 < ν) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    psiP ν q = weight ν 1 - ∑' j, (1 - q / 2) ^ (j + 1) * (weight ν (j + 1) - weight ν (j + 2)) := by
  unfold psiP S
  have := abel_geom (a := fun j => weight ν (j + 1)) (fun j => weight_nonneg ν _)
    (fun j => weight_le_one ν _) (r := 1 - q / 2) (by linarith) (by linarith)
  simp only [zero_add] at this
  rw [← this]; ring_nf

/-- The protected law is nondecreasing in the fidelity. -/
lemma psiP_mono_q {ν : ℝ} (hν : 0 < ν) : MonotoneOn (psiP ν) (Set.Icc 0 1) := by
  intro q hq q' hq' hqq
  rcases hq.1.eq_or_lt with h0 | h0
  · subst h0; unfold psiP; simp only [zero_div, zero_mul]
    exact mul_nonneg (by linarith [hq'.1]) (S_nonneg ν (by linarith [hq'.2]))
  have hq'0 : 0 < q' := lt_of_lt_of_le h0 hqq
  rw [psiP_eq_abel hν h0 hq.2, psiP_eq_abel hν hq'0 hq'.2]
  have hd : ∀ j, 0 ≤ weight ν (j + 1) - weight ν (j + 2) :=
    fun j => sub_nonneg.2 (weight_succ_le hν (j + 1))
  have hd1 : ∀ j, weight ν (j + 1) - weight ν (j + 2) ≤ 1 := fun j => by
    linarith [weight_le_one ν (j + 1), weight_nonneg ν (j + 2)]
  have hsum : ∀ r : ℝ, 0 ≤ r → r < 1 →
      Summable (fun j : ℕ => r ^ (j + 1) * (weight ν (j + 1) - weight ν (j + 2))) := fun r h0 h1 =>
    Summable.of_nonneg_of_le (fun j => mul_nonneg (pow_nonneg h0 _) (hd j))
      (fun j => mul_le_of_le_one_right (pow_nonneg h0 _) (hd1 j))
      ((summable_geometric_of_lt_one h0 h1).comp_injective (add_left_injective 1))
  have hle : ∑' j, (1 - q' / 2) ^ (j + 1) * (weight ν (j + 1) - weight ν (j + 2))
      ≤ ∑' j, (1 - q / 2) ^ (j + 1) * (weight ν (j + 1) - weight ν (j + 2)) :=
    Summable.tsum_le_tsum (fun j => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by linarith [hq'.2]) (by linarith) _) (hd j))
      (hsum _ (by linarith [hq'.2]) (by linarith)) (hsum _ (by linarith [hq.2]) (by linarith))
  linarith

lemma psiP_mono_nu {ν ν' : ℝ} (hν : 0 < ν) (hνν : ν ≤ ν') {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    psiP ν q ≤ psiP ν' q := by
  rcases hq0.eq_or_lt with h | h
  · subst h; simp [psiP]
  exact mul_le_mul_of_nonneg_left (S_mono_x hν hνν (by linarith) (by linarith)) (by linarith)

/-! ### Critical fidelities -/

lemma critical_le {f : ℝ → ℝ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (h : 1 / 2 < f t) :
    critical f ≤ t :=
  csInf_le ⟨0, fun _ hq => hq.1.1⟩ ⟨⟨ht0, ht1⟩, h⟩

lemma le_critical {f : ℝ → ℝ} (hmono : MonotoneOn f (Set.Icc 0 1)) (hne : 1 / 2 < f 1) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (h : f t < 1 / 2) : t ≤ critical f := by
  unfold critical
  refine le_csInf ⟨1, ⟨zero_le_one, le_rfl⟩, hne⟩ ?_
  rintro q ⟨hq, hfq⟩
  by_contra hc
  have := hmono hq ⟨ht0, ht1⟩ (lt_of_not_ge hc).le
  linarith

/-- Separated certificate: below `t₁` the first law exceeds one half, below `t₂ > t₁` the second
does not, so the first critical fidelity is strictly smaller. -/
lemma critical_lt {f g : ℝ → ℝ} (hg : MonotoneOn g (Set.Icc 0 1)) (hg1 : 1 / 2 < g 1)
    {t₁ t₂ : ℝ} (h0 : 0 ≤ t₁) (h12 : t₁ < t₂) (h2 : t₂ ≤ 1) (hf : 1 / 2 < f t₁) (hgt : g t₂ < 1 / 2) :
    critical f < critical g :=
  lt_of_le_of_lt (critical_le h0 (h12.le.trans h2) hf)
    (lt_of_lt_of_le h12 (le_critical hg hg1 (h0.trans h12.le) h2 hgt))

lemma half_le_critical {f : ℝ → ℝ} (hfloor : ∀ q ∈ Set.Icc (0 : ℝ) 1, f q ≤ q)
    (hne : 1 / 2 < f 1) : 1 / 2 ≤ critical f := by
  unfold critical
  refine le_csInf ⟨1, ⟨zero_le_one, le_rfl⟩, hne⟩ ?_
  rintro q ⟨hq, hfq⟩
  linarith [hfloor q hq]

lemma psiU_one_gt {ν : ℝ} (hν : 1 < ν) (σ : ℝ) : 1 / 2 < psiU ν σ 1 := by
  unfold psiU lawU
  have := one_lt_S hν (y := 1 / 2) (by norm_num) (by norm_num)
  norm_num; linarith

lemma psiUInert_one_gt {ν : ℝ} (hν : 1 < ν) : 1 / 2 < psiUInert ν 1 := by
  unfold psiUInert lawU
  have := one_lt_S hν (y := 1 / 2) (by norm_num) (by norm_num)
  norm_num; linarith

lemma psiP_one_gt {ν : ℝ} (hν : 1 < ν) : 1 / 2 < psiP ν 1 := by
  unfold psiP
  have := one_lt_S hν (y := 1 / 2) (by norm_num) (by norm_num)
  norm_num; linarith

end GeneticTakeoverProof
