module

public import GeneticTakeoverProof.Laws

/-!
# The exact throughput window (development file for the Palomar package)

Certificates and the window theorem for the long-template laws of `Laws.lean`.
-/

@[expose] public section

open Finset Filter Topology

namespace GeneticTakeoverProof

open GeneticTakeover

/-! ### Values and bounds at rational throughputs -/

lemma blockS_eq_tsum_plus {p d : ℕ} (hp : 0 < p) (hd : 0 < d) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    Sp p d y = ∑' j : ℕ, y ^ j * (1 / 2 : ℝ) ^ Dplus p d (j + 1) :=
  (tsum_periodic hp (fun j => Dplus_periodic p d (j + 1) hp hd (by omega)) hy0 hy1).symm

lemma Sp_nonneg {p d : ℕ} (hp : 0 < p) (hd : 0 < d) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    0 ≤ Sp p d y := by
  rw [blockS_eq_tsum_plus hp hd hy0 hy1]
  exact tsum_nonneg fun j => mul_nonneg (pow_nonneg hy0 j) (by positivity)

lemma S_eq_St {x : ℝ} {p d : ℕ} (hp : 0 < p) (hd : 0 < d) (hx : x = (p : ℝ) / d) {y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y < 1) : S x y = St p d y := by
  rw [hx]; exact S_rat hp hd hy0 hy1

lemma Sp_le_S {a x : ℝ} {p d : ℕ} (hp : 0 < p) (hd : 0 < d) (ha : a = (p : ℝ) / d) (hx : a < x)
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) : Sp p d y ≤ S x y := by
  rw [ha] at hx; exact S_ge_Sp hp hd hx hy0 hy1

lemma S_le_Sm' {b x : ℝ} {p d : ℕ} (hp : 0 < p) (hd : 0 < d) (hb : b = (p : ℝ) / d) (hx0 : 0 < x)
    (hx : x < b) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) : S x y ≤ Sm p d y := by
  rw [hb] at hx; exact S_le_Sm hp hd hx0 hx hy0 hy1

lemma St_le_S {a x : ℝ} {p d : ℕ} (hp : 0 < p) (hd : 0 < d) (ha : a = (p : ℝ) / d) (hx : a ≤ x)
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) : St p d y ≤ S x y := by
  have ha0 : 0 < a := by rw [ha]; positivity
  rw [← S_eq_St hp hd ha hy0 hy1]; exact S_mono_x ha0 hx hy0 hy1

lemma S_le_St {b x : ℝ} {p d : ℕ} (hp : 0 < p) (hd : 0 < d) (hb : b = (p : ℝ) / d) (hx0 : 0 < x)
    (hx : x ≤ b) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) : S x y ≤ St p d y := by
  rw [← S_eq_St hp hd hb hy0 hy1]; exact S_mono_x hx0 hx hy0 hy1

/-- The race at a rational mutant throughput `p/d`. -/
noncomputable def raceAt (p d : ℕ) (q : ℝ) : ℝ :=
  q / 2 * St p d (q / 2) / (1 - (1 - q) * St p d (q / 2) / 2)

lemma race_eq_raceAt {σ : ℝ} {p d : ℕ} (hp : 0 < p) (hd : 0 < d) (hσ : σ = (p : ℝ) / d) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : race σ q = raceAt p d q := by
  unfold race raceAt; rw [S_eq_St hp hd hσ (by linarith) (by linarith)]

/-! ### Bounds on the laws -/

lemma psiU_ge {ν σ q Ξ B : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hΞ0 : 0 ≤ Ξ) (hΞ : Ξ ≤ race σ q)
    (hB0 : 0 ≤ B) (hB : B ≤ S ν (q / 2)) : (q / 2 + (1 - q) / 2 * Ξ) * B ≤ psiU ν σ q := by
  unfold psiU lawU
  apply mul_le_mul _ hB hB0
  · have := race_nonneg (σ := σ) hq0 hq1; nlinarith
  · nlinarith

lemma psiU_le {ν σ q Ξ B : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hΞ : race σ q ≤ Ξ)
    (hB : S ν (q / 2) ≤ B) : psiU ν σ q ≤ (q / 2 + (1 - q) / 2 * Ξ) * B := by
  unfold psiU lawU
  have h0 := race_nonneg (σ := σ) hq0 hq1
  apply mul_le_mul (by nlinarith) hB (S_nonneg ν (by linarith)) (by nlinarith)

lemma psiUInert_ge {ν q B : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hB : B ≤ S ν (q / 2)) :
    (q / 2 + (1 - q) / 2 * q) * B ≤ psiUInert ν q :=
  mul_le_mul_of_nonneg_left hB (by nlinarith)

lemma psiUInert_le {ν q B : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hB : S ν (q / 2) ≤ B) :
    psiUInert ν q ≤ (q / 2 + (1 - q) / 2 * q) * B :=
  mul_le_mul_of_nonneg_left hB (by nlinarith)

lemma psiP_ge {ν q B : ℝ} (hq0 : 0 ≤ q) (hB : B ≤ S ν (1 - q / 2)) : q / 2 * B ≤ psiP ν q :=
  mul_le_mul_of_nonneg_left hB (by linarith)

lemma psiP_le {ν q B : ℝ} (hq0 : 0 ≤ q) (hB : S ν (1 - q / 2) ≤ B) : psiP ν q ≤ q / 2 * B :=
  mul_le_mul_of_nonneg_left hB (by linarith)

/-! ### Certificate rows -/

lemma unprot_row {ν σ t₁ t₂ : ℝ} (hν : 1 < ν) (h0 : 0 ≤ t₁) (h12 : t₁ < t₂) (h2 : t₂ ≤ 1)
    (hU : 1 / 2 < psiU ν σ t₁) (hP : psiP ν t₂ < 1 / 2) : qU ν σ < qP ν :=
  critical_lt (psiP_mono_q (by linarith)) (psiP_one_gt hν) h0 h12 h2 hU hP

lemma prot_row {ν σ t₁ t₂ : ℝ} (hν : 1 < ν) (h0 : 0 ≤ t₁) (h12 : t₁ < t₂) (h2 : t₂ ≤ 1)
    (hP : 1 / 2 < psiP ν t₁) (hU : psiU ν σ t₂ < 1 / 2) : qP ν < qU ν σ :=
  critical_lt (psiU_mono_q ν σ) (psiU_one_gt hν σ) h0 h12 h2 hP hU

lemma unprot_row_inert {ν t₁ t₂ : ℝ} (hν : 1 < ν) (h0 : 0 ≤ t₁) (h12 : t₁ < t₂) (h2 : t₂ ≤ 1)
    (hU : 1 / 2 < psiUInert ν t₁) (hP : psiP ν t₂ < 1 / 2) : qUInert ν < qP ν :=
  critical_lt (psiP_mono_q (by linarith)) (psiP_one_gt hν) h0 h12 h2 hU hP

lemma prot_row_inert {ν t₁ t₂ : ℝ} (hν : 1 < ν) (h0 : 0 ≤ t₁) (h12 : t₁ < t₂) (h2 : t₂ ≤ 1)
    (hP : 1 / 2 < psiP ν t₁) (hU : psiUInert ν t₂ < 1 / 2) : qP ν < qUInert ν :=
  critical_lt (psiUInert_mono_q ν) (psiUInert_one_gt hν) h0 h12 h2 hP hU

/-- From throughput two on, the protected master is better at every mutant speed. -/
lemma qP_le_of_two {ν : ℝ} (hν : 2 ≤ ν) : qP ν ≤ 49 / 100 := by
  apply critical_le (by norm_num) (by norm_num)
  have c : (1 : ℝ) / 2 < 49 / 100 / 2 * St 2 1 (1 - 49 / 100 / 2) := by
    norm_num [St, Sm, Sp, blockS, Dminus, Dplus, sum_range_succ]
  exact lt_of_lt_of_le c (psiP_ge (by norm_num)
    (St_le_S (by norm_num) (by norm_num) (by norm_num) hν (by norm_num) (by norm_num)))

lemma tail (σ : ℝ) {ν : ℝ} (hν : 2 ≤ ν) : qP ν < qU ν σ :=
  lt_of_le_of_lt (qP_le_of_two hν) (lt_of_lt_of_le (by norm_num)
    (half_le_critical (fun q hq => psiU_le_fidelity ν σ hq.1 hq.2) (psiU_one_gt (by linarith) σ)))

lemma tail_inert {ν : ℝ} (hν : 2 ≤ ν) : qP ν < qUInert ν :=
  lt_of_le_of_lt (qP_le_of_two hν) (lt_of_lt_of_le (by norm_num)
    (half_le_critical (fun q hq => psiUInert_le_fidelity ν hq.1 hq.2) (psiUInert_one_gt (by linarith))))

/-! ### The window theorem -/

/-- Mutants at half the master's speed: removing protection helps exactly for `1 < ν ≤ 4/3`. -/
theorem window_sigma_two :
    (∀ ν, 1 < ν → ν ≤ 4 / 3 → qU ν 2 < qP ν) ∧ (∀ ν, 4 / 3 < ν → qP ν < qU ν 2) := by
  have hr : ∀ q : ℝ, 0 ≤ q → q ≤ 1 → race 2 q = raceAt 2 1 q := fun q h0 h1 =>
    race_eq_raceAt (by norm_num) (by norm_num) (by norm_num) h0 h1
  refine ⟨fun ν h1 h43 => ?_, fun ν h43 => ?_⟩
  · rcases h43.lt_or_eq with h | rfl
    · apply unprot_row h1 (t₁ := 10983 / 17000) (t₂ := 11 / 17) (by norm_num) (by norm_num)
        (by norm_num)
      · have c : (1 : ℝ) / 2 < (10983 / 17000 / 2 + (1 - 10983 / 17000) / 2 *
            raceAt 2 1 (10983 / 17000)) * Sp 1 1 (10983 / 17000 / 2) := by
          norm_num [raceAt, St, Sm, Sp, blockS, Dminus, Dplus, sum_range_succ]
        refine lt_of_lt_of_le c (psiU_ge (by norm_num) (by norm_num) ?_ ?_ ?_ ?_)
        · rw [← hr _ (by norm_num) (by norm_num)]; exact race_nonneg (by norm_num) (by norm_num)
        · rw [hr _ (by norm_num) (by norm_num)]
        · exact Sp_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact Sp_le_S (by norm_num) (by norm_num) (by norm_num) h1 (by norm_num) (by norm_num)
      · have c : 11 / 17 / 2 * Sm 4 3 (1 - 11 / 17 / 2) < (1 : ℝ) / 2 := by
          norm_num [Sm, blockS, Dminus, sum_range_succ]
        exact lt_of_le_of_lt (psiP_le (by norm_num)
          (S_le_Sm' (by norm_num) (by norm_num) (by norm_num) (by linarith) h (by norm_num)
            (by norm_num))) c
    · apply unprot_row (by norm_num) (t₁ := 4493 / 7000) (t₂ := 9 / 14) (by norm_num) (by norm_num)
        (by norm_num)
      · have c : (1 : ℝ) / 2 < (4493 / 7000 / 2 + (1 - 4493 / 7000) / 2 *
            raceAt 2 1 (4493 / 7000)) * St 4 3 (4493 / 7000 / 2) := by
          norm_num [raceAt, St, Sm, Sp, blockS, Dminus, Dplus, sum_range_succ]
        refine lt_of_lt_of_le c (le_of_eq ?_)
        unfold psiU lawU
        rw [hr _ (by norm_num) (by norm_num),
          S_eq_St (p := 4) (d := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num)]
      · have c : 9 / 14 / 2 * St 4 3 (1 - 9 / 14 / 2) < (1 : ℝ) / 2 := by
          norm_num [St, Sm, Sp, blockS, Dminus, Dplus, sum_range_succ]
        refine lt_of_le_of_lt (le_of_eq ?_) c
        unfold psiP
        rw [S_eq_St (p := 4) (d := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)]
  · have h1 : 1 < ν := by linarith
    rcases lt_or_ge ν (3 / 2) with h | h
    · apply prot_row h1 (t₁ := 7 / 11) (t₂ := 7011 / 11000) (by norm_num) (by norm_num)
        (by norm_num)
      · have c : (1 : ℝ) / 2 < 7 / 11 / 2 * Sp 4 3 (1 - 7 / 11 / 2) := by
          norm_num [Sp, blockS, Dplus, sum_range_succ]
        exact lt_of_lt_of_le c (psiP_ge (by norm_num)
          (Sp_le_S (by norm_num) (by norm_num) (by norm_num) h43 (by norm_num) (by norm_num)))
      · have c : (7011 / 11000 / 2 + (1 - 7011 / 11000) / 2 * raceAt 2 1 (7011 / 11000)) *
            Sm 3 2 (7011 / 11000 / 2) < (1 : ℝ) / 2 := by
          norm_num [raceAt, St, Sm, Sp, blockS, Dminus, Dplus, sum_range_succ]
        exact lt_of_le_of_lt (psiU_le (by norm_num) (by norm_num)
          (le_of_eq (hr _ (by norm_num) (by norm_num)))
          (S_le_Sm' (by norm_num) (by norm_num) (by norm_num) (by linarith) h (by norm_num)
            (by norm_num))) c
    · rcases lt_or_ge ν 2 with h' | h'
      · apply prot_row h1 (t₁ := 3 / 5) (t₂ := 61 / 100) (by norm_num) (by norm_num) (by norm_num)
        · have c : (1 : ℝ) / 2 < 3 / 5 / 2 * St 3 2 (1 - 3 / 5 / 2) := by
            norm_num [St, Sm, Sp, blockS, Dminus, Dplus, sum_range_succ]
          exact lt_of_lt_of_le c (psiP_ge (by norm_num)
            (St_le_S (by norm_num) (by norm_num) (by norm_num) h (by norm_num) (by norm_num)))
        · have c : (61 / 100 / 2 + (1 - 61 / 100) / 2 * raceAt 2 1 (61 / 100)) *
              Sm 2 1 (61 / 100 / 2) < (1 : ℝ) / 2 := by
            norm_num [raceAt, St, Sm, Sp, blockS, Dminus, Dplus, sum_range_succ]
          exact lt_of_le_of_lt (psiU_le (by norm_num) (by norm_num)
            (le_of_eq (hr _ (by norm_num) (by norm_num)))
            (S_le_Sm' (by norm_num) (by norm_num) (by norm_num) (by linarith) h' (by norm_num)
              (by norm_num))) c
      · exact tail 2 h'

/-- Mutants at two thirds of the master's speed: removing protection helps exactly for
`1 < ν < 5/4`. -/
theorem window_sigma_three_halves :
    (∀ ν, 1 < ν → ν < 5 / 4 → qU ν (3 / 2) < qP ν) ∧ (∀ ν, 5 / 4 ≤ ν → qP ν < qU ν (3 / 2)) := by
  have hr : ∀ q : ℝ, 0 ≤ q → q ≤ 1 → race (3 / 2) q = raceAt 3 2 q := fun q h0 h1 =>
    race_eq_raceAt (by norm_num) (by norm_num) (by norm_num) h0 h1
  have hrn : ∀ q : ℝ, 0 ≤ q → q ≤ 1 → 0 ≤ raceAt 3 2 q := fun q h0 h1 => by
    rw [← hr q h0 h1]; exact race_nonneg h0 h1
  refine ⟨fun ν h1 h54 => ?_, fun ν h54 => ?_⟩
  · rcases le_or_gt ν (6 / 5) with h | h
    · apply unprot_row h1 (t₁ := 15249977 / 23000000) (t₂ := 61 / 92) (by norm_num) (by norm_num)
        (by norm_num)
      · have c : (1 : ℝ) / 2 < (15249977 / 23000000 / 2 + (1 - 15249977 / 23000000) / 2 *
            raceAt 3 2 (15249977 / 23000000)) * Sp 1 1 (15249977 / 23000000 / 2) := by
          norm_num [raceAt, St, Sm, Sp, blockS, Dminus, Dplus, sum_range_succ]
        exact lt_of_lt_of_le c (psiU_ge (by norm_num) (by norm_num) (hrn _ (by norm_num)
          (by norm_num)) (le_of_eq (hr _ (by norm_num) (by norm_num)).symm)
          (Sp_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num))
          (Sp_le_S (by norm_num) (by norm_num) (by norm_num) h1 (by norm_num) (by norm_num)))
      · have c : 61 / 92 / 2 * St 6 5 (1 - 61 / 92 / 2) < (1 : ℝ) / 2 := by
          norm_num [St, Sm, Sp, blockS, Dminus, Dplus, sum_range_succ]
        exact lt_of_le_of_lt (psiP_le (by norm_num)
          (S_le_St (by norm_num) (by norm_num) (by norm_num) (by linarith) h (by norm_num)
            (by norm_num))) c
    · apply unprot_row h1 (t₁ := 928111 / 1400000) (t₂ := 297 / 448) (by norm_num) (by norm_num)
        (by norm_num)
      · have c : (1 : ℝ) / 2 < (928111 / 1400000 / 2 + (1 - 928111 / 1400000) / 2 *
            raceAt 3 2 (928111 / 1400000)) * Sp 6 5 (928111 / 1400000 / 2) := by
          norm_num [raceAt, St, Sm, Sp, blockS, Dminus, Dplus, sum_range_succ]
        exact lt_of_lt_of_le c (psiU_ge (by norm_num) (by norm_num) (hrn _ (by norm_num)
          (by norm_num)) (le_of_eq (hr _ (by norm_num) (by norm_num)).symm)
          (Sp_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num))
          (Sp_le_S (by norm_num) (by norm_num) (by norm_num) h (by norm_num) (by norm_num)))
      · have c : 297 / 448 / 2 * Sm 5 4 (1 - 297 / 448 / 2) < (1 : ℝ) / 2 := by
          norm_num [Sm, blockS, Dminus, sum_range_succ]
        exact lt_of_le_of_lt (psiP_le (by norm_num)
          (S_le_Sm' (by norm_num) (by norm_num) (by norm_num) (by linarith) h54 (by norm_num)
            (by norm_num))) c
  · have h1 : 1 < ν := by linarith
    rcases h54.lt_or_eq with h54 | rfl
    · rcases lt_or_ge ν (7 / 5) with h | h
      · apply prot_row h1 (t₁ := 21 / 32) (t₂ := 2629 / 4000) (by norm_num) (by norm_num)
          (by norm_num)
        · have c : (1 : ℝ) / 2 < 21 / 32 / 2 * Sp 5 4 (1 - 21 / 32 / 2) := by
            norm_num [Sp, blockS, Dplus, sum_range_succ]
          exact lt_of_lt_of_le c (psiP_ge (by norm_num)
            (Sp_le_S (by norm_num) (by norm_num) (by norm_num) h54 (by norm_num) (by norm_num)))
        · have c : (2629 / 4000 / 2 + (1 - 2629 / 4000) / 2 * raceAt 3 2 (2629 / 4000)) *
              Sm 7 5 (2629 / 4000 / 2) < (1 : ℝ) / 2 := by
            norm_num [raceAt, St, Sm, Sp, blockS, Dminus, Dplus, sum_range_succ]
          exact lt_of_le_of_lt (psiU_le (by norm_num) (by norm_num)
            (le_of_eq (hr _ (by norm_num) (by norm_num)))
            (S_le_Sm' (by norm_num) (by norm_num) (by norm_num) (by linarith) h (by norm_num)
              (by norm_num))) c
      · rcases lt_or_ge ν 2 with h' | h'
        · apply prot_row h1 (t₁ := 7 / 11) (t₂ := 7011 / 11000) (by norm_num) (by norm_num)
            (by norm_num)
          · have c : (1 : ℝ) / 2 < 7 / 11 / 2 * St 7 5 (1 - 7 / 11 / 2) := by
              norm_num [St, Sm, Sp, blockS, Dminus, Dplus, sum_range_succ]
            exact lt_of_lt_of_le c (psiP_ge (by norm_num)
              (St_le_S (by norm_num) (by norm_num) (by norm_num) h (by norm_num) (by norm_num)))
          · have c : (7011 / 11000 / 2 + (1 - 7011 / 11000) / 2 * raceAt 3 2 (7011 / 11000)) *
                Sm 2 1 (7011 / 11000 / 2) < (1 : ℝ) / 2 := by
              norm_num [raceAt, St, Sm, Sp, blockS, Dminus, Dplus, sum_range_succ]
            exact lt_of_le_of_lt (psiU_le (by norm_num) (by norm_num)
              (le_of_eq (hr _ (by norm_num) (by norm_num)))
              (S_le_Sm' (by norm_num) (by norm_num) (by norm_num) (by linarith) h' (by norm_num)
                (by norm_num))) c
        · exact tail _ h'
    · apply prot_row (by norm_num) (t₁ := 33 / 50) (t₂ := 661 / 1000) (by norm_num) (by norm_num)
        (by norm_num)
      · have c : (1 : ℝ) / 2 < 33 / 50 / 2 * St 5 4 (1 - 33 / 50 / 2) := by
          norm_num [St, Sm, Sp, blockS, Dminus, Dplus, sum_range_succ]
        refine lt_of_lt_of_le c (le_of_eq ?_)
        unfold psiP
        rw [S_eq_St (p := 5) (d := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)]
      · have c : (661 / 1000 / 2 + (1 - 661 / 1000) / 2 * raceAt 3 2 (661 / 1000)) *
            St 5 4 (661 / 1000 / 2) < (1 : ℝ) / 2 := by
          norm_num [raceAt, St, Sm, Sp, blockS, Dminus, Dplus, sum_range_succ]
        refine lt_of_le_of_lt (le_of_eq ?_) c
        unfold psiU lawU
        rw [hr _ (by norm_num) (by norm_num),
          S_eq_St (p := 5) (d := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num)]

/-- Upper bounds valid for every mutant speed, from the inert-mutant law. -/
lemma prot_rows_large (σ : ℝ) {ν : ℝ} (h32 : 3 / 2 ≤ ν) :
    qP ν < qU ν σ ∧ qP ν < qUInert ν := by
  have h1 : 1 < ν := by linarith
  rcases h32.lt_or_eq with h | rfl
  · rcases lt_or_ge ν 2 with h' | h'
    · have cP : (1 : ℝ) / 2 < 4 / 7 / 2 * Sp 3 2 (1 - 4 / 7 / 2) := by
        norm_num [Sp, blockS, Dplus, sum_range_succ]
      have hP : 1 / 2 < psiP ν (4 / 7) := lt_of_lt_of_le cP (psiP_ge (by norm_num)
        (Sp_le_S (by norm_num) (by norm_num) (by norm_num) h (by norm_num) (by norm_num)))
      have cU : (407 / 700 / 2 + (1 - 407 / 700) / 2 * (407 / 700)) * Sm 2 1 (407 / 700 / 2)
          < (1 : ℝ) / 2 := by
        norm_num [Sm, blockS, Dminus, sum_range_succ]
      have hI : psiUInert ν (407 / 700) < 1 / 2 := lt_of_le_of_lt (psiUInert_le (by norm_num)
        (by norm_num) (S_le_Sm' (by norm_num) (by norm_num) (by norm_num) (by linarith) h'
          (by norm_num) (by norm_num))) cU
      exact ⟨prot_row h1 (by norm_num) (by norm_num) (by norm_num) hP
        (lt_of_le_of_lt (psiU_le_inert ν σ (by norm_num) (by norm_num)) hI),
        prot_row_inert h1 (by norm_num) (by norm_num) (by norm_num) hP hI⟩
    · exact ⟨tail σ h', tail_inert h'⟩
  · have hS : ∀ y : ℝ, 0 ≤ y → y < 1 → S (3 / 2) y = St 3 2 y := fun y h0 h1 =>
      S_eq_St (by norm_num) (by norm_num) (by norm_num) h0 h1
    have cP : (1 : ℝ) / 2 < 149 / 250 / 2 * St 3 2 (1 - 149 / 250 / 2) := by
      norm_num [St, Sm, Sp, blockS, Dminus, Dplus, sum_range_succ]
    have hP : 1 / 2 < psiP (3 / 2) (149 / 250) := by
      unfold psiP; rw [hS _ (by norm_num) (by norm_num)]; exact cP
    have cU : (597 / 1000 / 2 + (1 - 597 / 1000) / 2 * (597 / 1000)) * St 3 2 (597 / 1000 / 2)
        < (1 : ℝ) / 2 := by
      norm_num [St, Sm, Sp, blockS, Dminus, Dplus, sum_range_succ]
    have hI : psiUInert (3 / 2) (597 / 1000) < 1 / 2 := by
      unfold psiUInert lawU; rw [hS _ (by norm_num) (by norm_num)]; exact cU
    exact ⟨prot_row h1 (by norm_num) (by norm_num) (by norm_num) hP
      (lt_of_le_of_lt (psiU_le_inert _ σ (by norm_num) (by norm_num)) hI),
      prot_row_inert h1 (by norm_num) (by norm_num) (by norm_num) hP hI⟩

/-- Mutants at least three times slower than the master: removing protection helps exactly
for `1 < ν < 3/2`. -/
theorem window_sigma_ge_three {σ : ℝ} (hσ : 3 ≤ σ) :
    (∀ ν, 1 < ν → ν < 3 / 2 → qU ν σ < qP ν) ∧ (∀ ν, 3 / 2 ≤ ν → qP ν < qU ν σ) := by
  refine ⟨fun ν h1 h32 => ?_, fun ν h32 => (prot_rows_large σ h32).1⟩
  have hr : race 3 (78 / 125) = raceAt 3 1 (78 / 125) :=
    race_eq_raceAt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply unprot_row h1 (t₁ := 78 / 125) (t₂ := 5 / 8) (by norm_num) (by norm_num) (by norm_num)
  · have c : (1 : ℝ) / 2 < (78 / 125 / 2 + (1 - 78 / 125) / 2 * raceAt 3 1 (78 / 125)) *
        Sp 1 1 (78 / 125 / 2) := by
      norm_num [raceAt, St, Sm, Sp, blockS, Dminus, Dplus, sum_range_succ]
    refine lt_of_lt_of_le c (psiU_ge (by norm_num) (by norm_num) ?_ ?_
      (Sp_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (Sp_le_S (by norm_num) (by norm_num) (by norm_num) h1 (by norm_num) (by norm_num)))
    · rw [← hr]; exact race_nonneg (by norm_num) (by norm_num)
    · rw [← hr]; exact race_mono_sigma (by norm_num) hσ (by norm_num) (by norm_num)
  · have c : 5 / 8 / 2 * Sm 3 2 (1 - 5 / 8 / 2) < (1 : ℝ) / 2 := by
      norm_num [Sm, blockS, Dminus, sum_range_succ]
    exact lt_of_le_of_lt (psiP_le (by norm_num)
      (S_le_Sm' (by norm_num) (by norm_num) (by norm_num) (by linarith) h32 (by norm_num)
        (by norm_num))) c

/-- Inert mutants (`σ = ∞`): removing protection helps exactly for `1 < ν < 3/2`. -/
theorem window_inert :
    (∀ ν, 1 < ν → ν < 3 / 2 → qUInert ν < qP ν) ∧ (∀ ν, 3 / 2 ≤ ν → qP ν < qUInert ν) := by
  refine ⟨fun ν h1 h32 => ?_, fun ν h32 => (prot_rows_large 0 h32).2⟩
  apply unprot_row_inert h1 (t₁ := 123 / 200) (t₂ := 5 / 8) (by norm_num) (by norm_num)
    (by norm_num)
  · have c : (1 : ℝ) / 2 < (123 / 200 / 2 + (1 - 123 / 200) / 2 * (123 / 200)) *
        Sp 1 1 (123 / 200 / 2) := by
      norm_num [Sp, blockS, Dplus, sum_range_succ]
    exact lt_of_lt_of_le c (psiUInert_ge (by norm_num) (by norm_num)
      (Sp_le_S (by norm_num) (by norm_num) (by norm_num) h1 (by norm_num) (by norm_num)))
  · have c : 5 / 8 / 2 * Sm 3 2 (1 - 5 / 8 / 2) < (1 : ℝ) / 2 := by
      norm_num [Sm, blockS, Dminus, sum_range_succ]
    exact lt_of_le_of_lt (psiP_le (by norm_num)
      (S_le_Sm' (by norm_num) (by norm_num) (by norm_num) (by linarith) h32 (by norm_num)
        (by norm_num))) c

/-- Neutral mutants (`σ = 1`): removing protection never helps. -/
theorem no_window_neutral : ∀ ν, 1 < ν → qP ν < qU ν 1 := by
  intro ν h1
  rcases lt_or_ge ν 2 with h | h
  · apply prot_row h1 (t₁ := 11 / 16) (t₂ := 1377 / 2000) (by norm_num) (by norm_num)
      (by norm_num)
    · have c : (1 : ℝ) / 2 < 11 / 16 / 2 * Sp 1 1 (1 - 11 / 16 / 2) := by
        norm_num [Sp, blockS, Dplus, sum_range_succ]
      exact lt_of_lt_of_le c (psiP_ge (by norm_num)
        (Sp_le_S (by norm_num) (by norm_num) (by norm_num) h1 (by norm_num) (by norm_num)))
    · have c : (1377 / 2000 / 2 + (1 - 1377 / 2000) / 2 * raceAt 1 1 (1377 / 2000)) *
          Sm 2 1 (1377 / 2000 / 2) < (1 : ℝ) / 2 := by
        norm_num [raceAt, St, Sm, Sp, blockS, Dminus, Dplus, sum_range_succ]
      exact lt_of_le_of_lt (psiU_le (by norm_num) (by norm_num)
        (le_of_eq (race_eq_raceAt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num))) (S_le_Sm' (by norm_num) (by norm_num) (by norm_num) (by linarith) h
            (by norm_num) (by norm_num))) c
  · exact tail 1 h

/-- Witness: at `ν = 5/4`, inert mutants and `q = 31/50` the unprotected master has the better
chance. -/
theorem window_witness : 1 / 2 < psiUInert (5 / 4) (31 / 50) ∧ psiP (5 / 4) (31 / 50) < 1 / 2 := by
  have hS : ∀ y : ℝ, 0 ≤ y → y < 1 → S (5 / 4) y = St 5 4 y := fun y h0 h1 =>
    S_eq_St (by norm_num) (by norm_num) (by norm_num) h0 h1
  unfold psiUInert lawU psiP
  rw [hS _ (by norm_num) (by norm_num), hS _ (by norm_num) (by norm_num)]
  constructor <;> norm_num [St, Sm, Sp, blockS, Dminus, Dplus, sum_range_succ]

end GeneticTakeoverProof
