module

public import GeneticTakeoverProof.Defs

/-!
# The finite-`K` ceiling as a birth–death Dirichlet problem (development file)

With `n` masters among `K` positions a completion raises `n` with weight `q(K-n)` and lowers it
with weight `(1-q)n`. The probability of reaching `K` from `1` is the value at `1` of the unique
harmonic function with boundary values `0` and `1`; it equals `C_K(q)`.
-/

@[expose] public section

open Finset Filter Topology

namespace GeneticTakeoverProof

open GeneticTakeover

/-- Increments of the scale function. -/
noncomputable def scaleW (K : ℕ) (q : ℝ) (j : ℕ) : ℝ := ((1 - q) / q) ^ j / ((K - 1).choose j : ℝ)

/-- The scale function of the comparison chain, normalized to `0` at `0` and `1` at `K`. -/
noncomputable def scaleFn (K : ℕ) (q : ℝ) (n : ℕ) : ℝ :=
  (∑ j ∈ range n, scaleW K q j) / ∑ j ∈ range K, scaleW K q j

section

variable {K : ℕ} {q : ℝ}

lemma scaleW_pos (hq0 : 0 < q) (hq1 : q < 1) {j : ℕ} (hj : j < K) : 0 < scaleW K q j := by
  unfold scaleW
  have : 0 < ((K - 1).choose j : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have : 0 < (1 - q) / q := div_pos (by linarith) hq0
  positivity

lemma sum_scaleW_pos (hq0 : 0 < q) (hq1 : q < 1) (hK : 1 ≤ K) :
    0 < ∑ j ∈ range K, scaleW K q j :=
  sum_pos (fun j hj => scaleW_pos hq0 hq1 (mem_range.1 hj)) ⟨0, mem_range.2 (by omega)⟩

/-- Ratio of consecutive increments: `W_{n+1} q (K-n-1) = W_n (1-q)(n+1)`. -/
lemma scaleW_succ (hq0 : 0 < q) {n : ℕ} (hn : n + 1 < K) :
    scaleW K q (n + 1) * (q * ((K : ℝ) - ((n + 1 : ℕ) : ℝ)))
      = scaleW K q n * ((1 - q) * ((n + 1 : ℕ) : ℝ)) := by
  have hc := Nat.choose_succ_right_eq (K - 1) n
  have h1 : ((K - 1 - n : ℕ) : ℝ) = (K : ℝ) - 1 - n := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  have hcR : ((K - 1).choose (n + 1) : ℝ) * ((n : ℝ) + 1)
      = ((K - 1).choose n : ℝ) * ((K : ℝ) - 1 - n) := by
    rw [← h1]; exact_mod_cast hc
  have hC0 : (0 : ℝ) < ((K - 1).choose n : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hC1 : (0 : ℝ) < ((K - 1).choose (n + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have key : ((K : ℝ) - 1 - n) / ((K - 1).choose (n + 1) : ℝ)
      = ((n : ℝ) + 1) / ((K - 1).choose n : ℝ) := by
    rw [div_eq_div_iff hC1.ne' hC0.ne']; linarith
  unfold scaleW
  push_cast
  calc ((1 - q) / q) ^ (n + 1) / ((K - 1).choose (n + 1) : ℝ) * (q * ((K : ℝ) - (n + 1)))
      = ((1 - q) / q) ^ n * ((1 - q) / q * q) *
          (((K : ℝ) - 1 - n) / ((K - 1).choose (n + 1) : ℝ)) := by ring
    _ = ((1 - q) / q) ^ n * (1 - q) * (((n : ℝ) + 1) / ((K - 1).choose n : ℝ)) := by
        rw [div_mul_cancel₀ _ hq0.ne', key]
    _ = _ := by ring

lemma denom_pos (hq0 : 0 < q) (hq1 : q < 1) {n : ℕ} (hn : n < K) :
    0 < q * ((K : ℝ) - n) + (1 - q) * n := by
  have : (n : ℝ) < K := by exact_mod_cast hn
  have : 0 ≤ (1 - q) * (n : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg n)
  nlinarith

/-- The first-step equation in increment form. -/
lemma harmonic_iff_increment (hq0 : 0 < q) (hq1 : q < 1) {h : ℕ → ℝ} {n : ℕ} (hn : n + 1 < K) :
    h (n + 1) = upProb K q (n + 1) * h (n + 2) + (1 - upProb K q (n + 1)) * h n ↔
      q * ((K : ℝ) - ((n + 1 : ℕ) : ℝ)) * (h (n + 2) - h (n + 1))
        = (1 - q) * ((n + 1 : ℕ) : ℝ) * (h (n + 1) - h n) := by
  have hD := denom_pos hq0 hq1 hn
  unfold upProb
  set a := q * ((K : ℝ) - ((n + 1 : ℕ) : ℝ))
  set b := (1 - q) * ((n + 1 : ℕ) : ℝ)
  have e : 1 - a / (a + b) = b / (a + b) := by field_simp; ring
  rw [e]
  constructor
  · intro h1
    have : h (n + 1) * (a + b) = a * h (n + 2) + b * h n := by
      rw [h1]; field_simp
    linarith
  · intro h1
    field_simp
    linarith

/-- The scale function solves the Dirichlet problem of the comparison chain. -/
theorem scaleFn_dirichlet (hq0 : 0 < q) (hq1 : q < 1) (hK : 1 ≤ K) :
    scaleFn K q 0 = 0 ∧ scaleFn K q K = 1 ∧ Harmonic K (upProb K q) (scaleFn K q) ∧
      scaleFn K q 1 = ceiling K q := by
  have hZ := sum_scaleW_pos hq0 hq1 hK
  refine ⟨by simp [scaleFn], div_self hZ.ne', fun n hn => ?_, ?_⟩
  · rw [harmonic_iff_increment hq0 hq1 hn]
    have e1 : scaleFn K q (n + 2) - scaleFn K q (n + 1)
        = scaleW K q (n + 1) / ∑ j ∈ range K, scaleW K q j := by
      unfold scaleFn; rw [← sub_div, show n + 2 = n + 1 + 1 from rfl, sum_range_succ_sub_sum]
    have e2 : scaleFn K q (n + 1) - scaleFn K q n = scaleW K q n / ∑ j ∈ range K, scaleW K q j := by
      unfold scaleFn; rw [← sub_div, sum_range_succ_sub_sum]
    rw [e1, e2, mul_div_assoc', mul_div_assoc']
    congr 1
    linear_combination scaleW_succ hq0 hn
  · unfold scaleFn ceiling scaleW
    simp [div_eq_mul_inv]

/-- Uniqueness: every solution of the Dirichlet problem equals the scale function; in particular
its value at `1` is `C_K(q)`. -/
theorem dirichlet_unique (hq0 : 0 < q) (hq1 : q < 1) (hK : 1 ≤ K) {h : ℕ → ℝ} (h0 : h 0 = 0)
    (hKv : h K = 1) (hh : Harmonic K (upProb K q) h) :
    (∀ n ≤ K, h n = scaleFn K q n) ∧ h 1 = ceiling K q := by
  have hW0 : scaleW K q 0 = 1 := by simp [scaleW]
  -- increments are proportional to the scale increments
  have hinc : ∀ n, n < K → h (n + 1) - h n = (h 1 - h 0) * scaleW K q n := by
    intro n
    induction n with
    | zero => intro _; rw [hW0, mul_one]
    | succ m ih =>
      intro hm
      have hstep := (harmonic_iff_increment hq0 hq1 hm).1 (hh m hm)
      have hW := scaleW_succ hq0 hm
      have hpos : 0 < q * ((K : ℝ) - ((m + 1 : ℕ) : ℝ)) := by
        have : ((m + 1 : ℕ) : ℝ) < K := by exact_mod_cast hm
        exact mul_pos hq0 (by linarith)
      rw [ih (by omega)] at hstep
      apply mul_left_cancel₀ hpos.ne'
      rw [show m + 1 + 1 = m + 2 by ring, hstep]
      calc (1 - q) * ((m + 1 : ℕ) : ℝ) * ((h 1 - h 0) * scaleW K q m)
          = (h 1 - h 0) * (scaleW K q m * ((1 - q) * ((m + 1 : ℕ) : ℝ))) := by ring
        _ = (h 1 - h 0) * (scaleW K q (m + 1) * (q * ((K : ℝ) - ((m + 1 : ℕ) : ℝ)))) := by
            rw [hW]
        _ = _ := by ring
  have hval : ∀ n ≤ K, h n = (h 1 - h 0) * ∑ j ∈ range n, scaleW K q j := by
    intro n hn
    have := sum_range_sub h n
    rw [h0, sub_zero] at this
    rw [← this, mul_sum]
    exact sum_congr rfl fun j hj => hinc j (by simp at hj; omega)
  have hZ := sum_scaleW_pos hq0 hq1 hK
  have h1 : h 1 - h 0 = (∑ j ∈ range K, scaleW K q j)⁻¹ := by
    have := hval K le_rfl
    rw [hKv] at this
    exact eq_inv_of_mul_eq_one_left this.symm
  have hall : ∀ n ≤ K, h n = scaleFn K q n := by
    intro n hn; rw [hval n hn, h1, scaleFn, div_eq_inv_mul]
  refine ⟨hall, ?_⟩
  rw [hall 1 hK]; exact (scaleFn_dirichlet hq0 hq1 hK).2.2.2

/-- The scale function is nondecreasing. -/
lemma scaleFn_mono (hq0 : 0 < q) (hq1 : q < 1) (hK : 1 ≤ K) {m n : ℕ} (hmn : m ≤ n)
    (hn : n ≤ K) : scaleFn K q m ≤ scaleFn K q n := by
  unfold scaleFn
  apply div_le_div_of_nonneg_right _ (sum_scaleW_pos hq0 hq1 hK).le
  apply sum_le_sum_of_subset_of_nonneg (range_mono hmn)
  intro j hj _
  exact (scaleW_pos hq0 hq1 (by simp at hj; omega)).le

/-- Comparison: for any birth–death chain whose up-probabilities are at most those of the
comparison chain on the interior states, the probability of reaching `K` from `1` is at most `C_K(q)`. -/
theorem dominated_le_ceiling (hq0 : 0 < q) (hq1 : q < 1) (hK : 1 ≤ K) {p : ℕ → ℝ}
    (hp0 : ∀ n, 0 < n → n < K → 0 ≤ p n)
    (hp : ∀ n, 0 < n → n < K → p n ≤ upProb K q n)
    {g : ℕ → ℝ} (g0 : g 0 = 0) (gK : g K = 1) (hg : Harmonic K p g) : g 1 ≤ ceiling K q := by
  obtain ⟨-, -, hharm, hval⟩ := scaleFn_dirichlet hq0 hq1 hK
  set f := fun n => g n - scaleFn K q n with hf
  -- `f` is subharmonic for `p`
  have hsub : ∀ n, n + 1 < K → f (n + 1) ≤ p (n + 1) * f (n + 2) + (1 - p (n + 1)) * f n := by
    intro n hn
    have hs := hharm n hn
    have hmono := scaleFn_mono hq0 hq1 hK (m := n) (n := n + 2) (by omega) (by omega)
    have hpq := hp (n + 1) (by omega) hn
    simp only [hf]
    rw [hg n hn]
    nlinarith [hp0 (n + 1) (by omega) hn]
  -- maximum principle on `{0, …, K}`
  obtain ⟨m, hmK, hmax⟩ := (range (K + 1)).exists_max_image f ⟨0, by simp⟩
  simp only [mem_range] at hmK
  have hmax' : ∀ n ≤ K, f n ≤ f m := fun n hn => hmax n (by simp; omega)
  have hf0 : f 0 = 0 := by simp [hf, g0, scaleFn]
  have hfK : f K = 0 := by simp only [hf, gK, (scaleFn_dirichlet hq0 hq1 hK).2.1, sub_self]
  -- the smallest maximizer is a boundary point
  have hex : ∃ n, n ≤ K ∧ f n = f m := ⟨m, by omega, rfl⟩
  classical
  obtain ⟨k, hk, hkmin⟩ : ∃ k, (k ≤ K ∧ f k = f m) ∧ ∀ j < k, ¬ (j ≤ K ∧ f j = f m) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have hM : f m ≤ 0 := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · rw [← hk.2, hk0, hf0]
    · rcases eq_or_lt_of_le hk.1 with hkK | hkK
      · rw [← hk.2, hkK, hfK]
      · exfalso
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have h1 := hsub j hkK
        have h2 := hmax' (j + 2) (by omega)
        have h3 : f j < f m := lt_of_le_of_ne (hmax' j (by omega))
          (fun he => hkmin j (by omega) ⟨by omega, he⟩)
        rw [hk.2] at h1
        have hup : upProb K q (j + 1) < 1 := by
          unfold upProb
          rw [div_lt_one (denom_pos hq0 hq1 hkK)]
          have : 0 < (1 - q) * ((j + 1 : ℕ) : ℝ) := mul_pos (sub_pos.mpr hq1) (by positivity)
          linarith
        have hlt := (hp (j + 1) (by omega) hkK).trans_lt hup
        nlinarith [hp0 (j + 1) (by omega) hkK]
  have := hmax' 1 hK
  simp only [hf] at this
  rw [← hval]
  linarith

/-- Eventual fixation from one master is bounded by `C_K(q)`. The hitting probability is
the supremum of finite-horizon first-step iterates, with absorption at zero and at capacity. -/
theorem fixation_sup_le_ceiling {K : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hK : 1 ≤ K)
    {p : ℕ → ℝ} (hp0 : ∀ n, 0 < n → n < K → 0 ≤ p n)
    (hp : ∀ n, 0 < n → n < K → p n ≤ upProb K q n) :
    (⨆ t : ℕ, fixationBy K p t 1) ≤ ceiling K q := by
  obtain ⟨hzero, htop, harm, hval⟩ := scaleFn_dirichlet hq0 hq1 hK
  have bound (t n : ℕ) (hn : n ≤ K) : fixationBy K p t n ≤ scaleFn K q n := by
    induction t generalizing n with
    | zero =>
      by_cases he : n = K
      · subst n; simp [fixationBy, htop]
      · simp only [fixationBy, ite_eq_right he]
        simpa only [hzero] using scaleFn_mono hq0 hq1 hK (Nat.zero_le n) hn
    | succ t ih =>
      rcases eq_or_lt_of_le hn with rfl | hn
      · simp [fixationBy, htop]
      cases n with
      | zero => simp [fixationBy, Nat.ne_of_lt hn, hzero]
      | succ j =>
        have hj : 0 < j + 1 := Nat.succ_pos j
        have pp := hp (j + 1) hj hn
        have pp0 := hp0 (j + 1) hj hn
        have hu : upProb K q (j + 1) < 1 := by
          unfold upProb
          rw [div_lt_one (denom_pos hq0 hq1 hn)]
          have : 0 < (1 - q) * ((j + 1 : ℕ) : ℝ) := mul_pos (sub_pos.mpr hq1) (by positivity)
          linarith
        have down : 0 ≤ 1 - p (j + 1) := by linarith
        have hs := scaleFn_mono hq0 hq1 hK (m := j) (n := j + 2) (by omega) (by omega)
        simp only [fixationBy, ite_eq_right (Nat.ne_of_lt hn), ite_eq_left (And.intro hj hn),
          Nat.add_one_sub_one]
        calc
          _ ≤ p (j + 1) * scaleFn K q (j + 2) + (1 - p (j + 1)) * scaleFn K q j :=
            add_le_add (mul_le_mul_of_nonneg_left (ih (j + 2) (by omega)) pp0)
              (mul_le_mul_of_nonneg_left (ih j (by omega)) down)
          _ ≤ scaleFn K q (j + 1) := by
            have h := harm j hn
            nlinarith [mul_nonneg (sub_nonneg.mpr pp) (sub_nonneg.mpr hs)]
  apply ciSup_le
  intro t
  exact (bound t 1 hK).trans hval.le

end

/-! ### Values and limits -/

theorem ceiling_two {q : ℝ} (hq : 0 < q) : ceiling 2 q = q := by
  unfold ceiling
  simp [sum_range_succ]
  field_simp
  ring

/-- Exponential decay below fidelity one half: `C_K(q) ≤ (q/(1-q))^{K-1}`. -/
theorem ceiling_le_pow {K : ℕ} (hK : 1 ≤ K) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ceiling K q ≤ (q / (1 - q)) ^ (K - 1) := by
  unfold ceiling
  set r := (1 - q) / q with hr
  have hrpos : 0 < r := div_pos (by linarith) hq0
  have hlast : r ^ (K - 1) ≤ ∑ j ∈ range K, r ^ j / ((K - 1).choose j : ℝ) := by
    have hmem : K - 1 ∈ range K := mem_range.mpr (by omega)
    have := single_le_sum (f := fun j => r ^ j / ((K - 1).choose j : ℝ))
      (fun j _ => div_nonneg (pow_nonneg hrpos.le _) (Nat.cast_nonneg _)) hmem
    simpa [Nat.choose_self] using this
  have hpos : 0 < r ^ (K - 1) := pow_pos hrpos _
  have hinv : q / (1 - q) = r⁻¹ := by rw [hr, inv_div]
  rw [hinv, inv_pow]
  exact inv_anti₀ hpos hlast

lemma le_choose : ∀ n j : ℕ, 1 ≤ j → j < n → n ≤ n.choose j
  | 0, _, _, h2 => by omega
  | _ + 1, 0, h1, _ => by omega
  | n + 1, i + 1, _, h2 => by
    rw [Nat.choose_succ_succ']
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · have := le_choose n i hi (by omega)
      have := Nat.choose_pos (show i + 1 ≤ n by omega)
      omega

lemma choose_two_le : ∀ n j : ℕ, 2 ≤ j → j + 2 ≤ n → n.choose 2 ≤ n.choose j
  | 0, _, _, h2 => by omega
  | _ + 1, 0, h1, _ => by omega
  | n + 1, i + 1, h1, h2 => by
    rw [Nat.choose_succ_succ' n i, Nat.choose_succ_succ' n 1, Nat.choose_one_right]
    rcases Nat.lt_or_ge i 2 with hi | hi
    · obtain rfl : i = 1 := by omega
      simp [Nat.choose_one_right]
    · have := choose_two_le n i hi (by omega)
      have := le_choose n (i + 1) (by omega) (by omega)
      have h2 : n.choose (1 + 1) = n.choose 2 := rfl
      omega

/-- Two-sided bound on the ceiling's normalizer for `r = (1-q)/q ≤ 1`. -/
lemma normalizer_bounds {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (m : ℕ) :
    1 + r ^ (m + 4) ≤ ∑ j ∈ range (m + 5), r ^ j / ((m + 4).choose j : ℝ) ∧
      ∑ j ∈ range (m + 5), r ^ j / ((m + 4).choose j : ℝ) ≤ 1 + r ^ (m + 4) + 4 / (m + 4) := by
  set n : ℕ := m + 4 with hn
  have hnR : (4 : ℝ) ≤ n := by rw [hn]; push_cast; linarith
  set a : ℕ → ℝ := fun j => r ^ j / (n.choose j : ℝ) with ha
  have hsplit : ∑ j ∈ range (m + 5), a j
      = a 0 + a 1 + (∑ i ∈ range (m + 1), a (i + 2)) + a (m + 3) + a (m + 4) := by
    rw [sum_range_succ, sum_range_succ, sum_range_succ', sum_range_succ']
    ring
  have ha0 : a 0 = 1 := by simp [ha]
  have han : a (m + 4) = r ^ (m + 4) := by simp [ha, hn]
  have ha1 : a 1 ≤ 1 / n := by
    simp only [ha, pow_one, Nat.choose_one_right]
    exact div_le_div_of_nonneg_right hr1 (by positivity)
  have ha3 : a (m + 3) ≤ 1 / n := by
    simp only [ha]
    have : n.choose (m + 3) = n := by
      rw [hn, show m + 4 = (m + 3) + 1 by ring, Nat.choose_succ_self_right]
    rw [this]
    exact div_le_div_of_nonneg_right (pow_le_one₀ hr0 hr1) (by positivity)
  have hC2 : (2 : ℝ) / (n * (n - 1)) = 1 / (n.choose 2 : ℝ) := by
    rw [Nat.choose_two_right, Nat.cast_div (Nat.two_dvd_mul_sub_one n) (by norm_num)]
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
    field_simp
  have hmid : ∀ i ∈ range (m + 1), a (i + 2) ≤ 2 / (n * (n - 1)) := by
    intro i hi
    simp at hi
    rw [hC2]
    simp only [ha]
    have hc := choose_two_le n (i + 2) (by omega) (by omega)
    have hc2 : (0 : ℝ) < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    calc r ^ (i + 2) / (n.choose (i + 2) : ℝ) ≤ 1 / (n.choose (i + 2) : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_one₀ hr0 hr1) (Nat.cast_nonneg _)
      _ ≤ 1 / (n.choose 2 : ℝ) := one_div_le_one_div_of_le hc2 (by exact_mod_cast hc)
  have hmid_sum : ∑ i ∈ range (m + 1), a (i + 2) ≤ 2 / n := by
    calc ∑ i ∈ range (m + 1), a (i + 2) ≤ ∑ i ∈ range (m + 1), 2 / ((n : ℝ) * (n - 1)) :=
          sum_le_sum hmid
      _ = (m + 1) * (2 / ((n : ℝ) * (n - 1))) := by simp
      _ ≤ 2 / n := by
          rw [hn]; push_cast
          have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          have hp : (0 : ℝ) < ((m : ℝ) + 4) * ((m : ℝ) + 4 - 1) := by nlinarith
          rw [mul_div_assoc', div_le_div_iff₀ hp (by positivity)]
          nlinarith
  have hmid_nonneg : 0 ≤ ∑ i ∈ range (m + 1), a (i + 2) :=
    sum_nonneg fun i _ => div_nonneg (pow_nonneg hr0 _) (Nat.cast_nonneg _)
  have ha1' : 0 ≤ a 1 := div_nonneg (pow_nonneg hr0 _) (Nat.cast_nonneg _)
  have ha3' : 0 ≤ a (m + 3) := div_nonneg (pow_nonneg hr0 _) (Nat.cast_nonneg _)
  have h4 : 1 / (n : ℝ) + 1 / n + 2 / n = 4 / n := by ring
  change 1 + r ^ (m + 4) ≤ ∑ j ∈ range (m + 5), a j ∧ ∑ j ∈ range (m + 5), a j ≤ _
  rw [hsplit, ha0, han]
  constructor
  · linarith
  · have : (4 : ℝ) / (m + 4) = 4 / n := by rw [hn]; push_cast; ring
    rw [this]; linarith

lemma tendsto_ceiling_aux {q L : ℝ} (hq0 : 0 < q) (hq : 1 / 2 ≤ q) (hq1 : q ≤ 1)
    (hL : Tendsto (fun m : ℕ => ((1 - q) / q) ^ (m + 4)) atTop (𝓝 L)) (hL0 : 0 ≤ L) :
    Tendsto (fun K => ceiling K q) atTop (𝓝 (1 + L)⁻¹) := by
  set r := (1 - q) / q with hr
  have hr0 : 0 ≤ r := div_nonneg (by linarith) hq0.le
  have hr1 : r ≤ 1 := by rw [hr, div_le_one hq0]; linarith
  rw [← tendsto_add_atTop_iff_nat 5]
  have hlo : Tendsto (fun m : ℕ => 1 + r ^ (m + 4)) atTop (𝓝 (1 + L)) := hL.const_add 1
  have hhi : Tendsto (fun m : ℕ => 1 + r ^ (m + 4) + 4 / ((m : ℝ) + 4)) atTop (𝓝 (1 + L)) := by
    have h4 : Tendsto (fun m : ℕ => 4 / ((m : ℝ) + 4)) atTop (𝓝 0) := by
      have := (tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ)).comp (tendsto_add_atTop_nat 4)
      refine this.congr (fun m => ?_); simp
    simpa using hlo.add h4
  have hZ := tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
    (fun m => (normalizer_bounds hr0 hr1 m).1) (fun m => (normalizer_bounds hr0 hr1 m).2)
  have hinv := hZ.inv₀ (by linarith)
  refine hinv.congr (fun m => ?_)
  simp [ceiling, hr]

/-- Theorem (finite-`K` ceiling): `C_K(q) → 1`, `1/2` or `0` as `K → ∞` according as
`q > 1/2`, `q = 1/2` or `q < 1/2`. -/
theorem tendsto_ceiling {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (1 / 2 < q → Tendsto (fun K => ceiling K q) atTop (𝓝 1)) ∧
      (q = 1 / 2 → Tendsto (fun K => ceiling K q) atTop (𝓝 (1 / 2))) ∧
      (q < 1 / 2 → Tendsto (fun K => ceiling K q) atTop (𝓝 0)) := by
  refine ⟨fun hq => ?_, fun hq => ?_, fun hq => ?_⟩
  · have hr0 : 0 ≤ (1 - q) / q := div_nonneg (by linarith) hq0.le
    have hr1 : (1 - q) / q < 1 := by rw [div_lt_one hq0]; linarith
    have hL := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp (tendsto_add_atTop_nat 4)
    simpa using tendsto_ceiling_aux hq0 hq.le hq1 hL le_rfl
  · subst hq
    have hL : Tendsto (fun m : ℕ => ((1 - 1 / 2) / (1 / 2) : ℝ) ^ (m + 4)) atTop (𝓝 1) := by
      norm_num
    have := tendsto_ceiling_aux (by norm_num) le_rfl (by norm_num) hL zero_le_one
    norm_num at this ⊢; exact this
  · have hq1' : q < 1 := by linarith
    have hs0 : 0 ≤ q / (1 - q) := div_nonneg hq0.le (by linarith)
    have hs1 : q / (1 - q) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hup : Tendsto (fun K : ℕ => (q / (1 - q)) ^ (K - 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hs0 hs1).comp (tendsto_sub_atTop_nat 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · refine Eventually.of_forall fun K => ?_
      unfold ceiling
      exact inv_nonneg.2 (sum_nonneg fun j _ =>
        div_nonneg (pow_nonneg (div_nonneg (by linarith) hq0.le) _) (Nat.cast_nonneg _))
    · filter_upwards [eventually_ge_atTop 1] with K hK
      exact ceiling_le_pow hK hq0 hq1'

end GeneticTakeoverProof
