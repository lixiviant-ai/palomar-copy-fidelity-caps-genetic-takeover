module

public import GeneticTakeoverProof.Defs

/-! Finite-volume stationary tails for the reduced oligomer chain. -/

@[expose] public section

open Finset GeneticTakeover

namespace GeneticTakeoverProof

private theorem activity_mono {k x y : ℝ} (hk : 0 < k) (hx : 0 ≤ x) (hxy : x ≤ y) :
    activity k x ≤ activity k y := by
  unfold activity
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) hk.le]

private theorem equilibrium_birth {Ω ct s l κ γ u : ℝ} (hΩ : 0 < Ω) (hl : 0 < l)
    (heq : ct * activity κ (s - l * u) = l * (γ * u)) :
    Ω * ct * activity (Ω * κ) (Ω * (s - l * u)) / l = Ω * (γ * u) := by
  have scale (x : ℝ) : activity (Ω * κ) (Ω * x) = activity κ x := by
    unfold activity
    rw [← mul_add, mul_div_mul_left _ _ hΩ.ne']
  rw [scale, mul_assoc, heq]
  field_simp

private theorem birth_above {Ω ct s l κ γ u : ℝ} (hΩ : 0 < Ω) (hct : 0 ≤ ct)
    (hs : 0 ≤ s) (hl : 0 < l) (hκ : 0 < κ) (hγ : 0 < γ) (hu : 0 < u)
    (heq : ct * activity κ (s - l * u) = l * (γ * u))
    (n : ℕ) (hn : Ω * u ≤ n) : oligomerBirth Ω ct s l (Ω * κ) n ≤ Ω * (γ * u) := by
  unfold oligomerBirth
  split_ifs with h
  · have hncap : (n : ℝ) ≤ Ω * s / l :=
      (show (n : ℝ) ≤ (⌊Ω * s / l⌋₊ : ℝ) by exact_mod_cast h.le).trans
        (Nat.floor_le (div_nonneg (mul_nonneg hΩ.le hs) hl.le))
    have hstock : 0 ≤ Ω * s - l * n := by linarith [(le_div_iff₀ hl).mp hncap]
    rw [← equilibrium_birth hΩ hl heq]
    apply div_le_div_of_nonneg_right _ hl.le
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hΩ.le hct)
    apply activity_mono (mul_pos hΩ hκ) hstock
    nlinarith [mul_le_mul_of_nonneg_left hn hl.le]
  · positivity

private theorem birth_below {Ω ct s l κ γ u : ℝ} (hΩ : 0 < Ω) (hct : 0 ≤ ct)
    (hl : 0 < l) (hκ : 0 < κ) (hfree : 0 ≤ s - l * u)
    (heq : ct * activity κ (s - l * u) = l * (γ * u))
    (n : ℕ) (hn : (n : ℝ) + 1 ≤ Ω * u) :
    Ω * (γ * u) ≤ oligomerBirth Ω ct s l (Ω * κ) n := by
  have hcap : Ω * u ≤ Ω * s / l := by
    rw [le_div_iff₀ hl]
    nlinarith [mul_nonneg hΩ.le hfree]
  have hc : n + 1 ≤ ⌊Ω * s / l⌋₊ := by
    apply Nat.le_floor
    push_cast
    exact hn.trans hcap
  rw [oligomerBirth, ite_eq_left (by omega), ← equilibrium_birth hΩ hl heq]
  apply div_le_div_of_nonneg_right _ hl.le
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hΩ.le hct)
  apply activity_mono (mul_pos hΩ hκ) (mul_nonneg hΩ.le hfree)
  nlinarith [mul_le_mul_of_nonneg_left (show (n : ℝ) ≤ Ω * u by linarith) hl.le]

/-- Summing translated masses charges each feasible state at most once. -/
private theorem shift_mass {S T : Finset ℕ} {μ : ℕ → ℝ} {f : ℕ → ℕ}
    (hμ : ∀ n, 0 ≤ μ n) (hm : ∀ n ∈ S, f n ∈ T)
    (hi : Set.InjOn f (S : Set ℕ)) : ∑ n ∈ S, μ (f n) ≤ ∑ n ∈ T, μ n := by
  classical
  rw [← Finset.sum_image hi]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
    exact hm j hj
  · exact fun n _ _ => hμ n

private theorem upper_iter {μ : ℕ → ℝ} {r z : ℝ} (hr : 0 ≤ r)
    (step : ∀ j : ℕ, z ≤ j → μ (j + 1) ≤ r * μ j) (j d : ℕ) (hj : z ≤ j) :
    μ (j + d) ≤ r ^ d * μ j := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hd : z ≤ (↑(j + d) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) d]
    calc
      μ (j + d + 1) ≤ r * μ (j + d) := step _ hd
      _ ≤ r * (r ^ d * μ j) := mul_le_mul_of_nonneg_left ih hr
      _ = r ^ (d + 1) * μ j := by ring

private theorem lower_iter {μ : ℕ → ℝ} {r z : ℝ} (hr : 0 ≤ r)
    (step : ∀ j : ℕ, (j : ℝ) + 1 ≤ z → μ j ≤ r * μ (j + 1))
    (j d : ℕ) (hj : (↑(j + d) : ℝ) ≤ z) : μ j ≤ r ^ d * μ (j + d) := by
  induction d generalizing j with
  | zero => simp
  | succ d ih =>
    have hj' : (↑(j+1+d) : ℝ) ≤ z := by rwa [show j+1+d=j+(d+1) by omega]
    have h1 : (j : ℝ) + 1 ≤ z := by push_cast at hj; linarith [Nat.cast_nonneg (α := ℝ) d]
    calc
      μ j ≤ r * μ (j+1) := step _ h1
      _ ≤ r * (r ^ d * μ (j+1+d)) := mul_le_mul_of_nonneg_left (ih _ hj') hr
      _ = r ^ (d+1) * μ (j+(d+1)) := by rw [show j+1+d=j+(d+1) by omega]; ring

/-- For an equilibrium oligomer density u below the washout cutoff c, bound the
stationary mass at and above c for every volume. The free-stock cutoff is s − l c. -/
theorem oligomer_washout_tail {Ω ct s l κ γ u c : ℝ} (hΩ : 0 < Ω) (hct : 0 ≤ ct)
    (hl : 0 < l) (hκ : 0 < κ) (hγ : 0 < γ) (hu : 0 < u) (hfree : 0 ≤ s - l * u)
    (heq : ct * activity κ (s - l * u) = l * (γ * u)) (hc : u < c)
    (μ : ℕ → ℝ) (hμ : ∀ n, 0 ≤ μ n)
    (hnorm : ∑ n ∈ range (⌊Ω * s / l⌋₊ + 1), μ n = 1)
    (hbal : ∀ n, μ n * oligomerBirth Ω ct s l (Ω * κ) n = μ (n + 1) * (γ * (n + 1))) :
    let h := (u + c) / 2
    (∑ n ∈ (range (⌊Ω * s / l⌋₊ + 1)).filter (fun n : ℕ => Ω * c ≤ (n : ℝ)), μ n)
      ≤ (u / h) ^ ⌊Ω * (c - h)⌋₊ := by
  let h := (u + c) / 2
  let d := ⌊Ω * (c - h)⌋₊
  let T := range (⌊Ω * s / l⌋₊ + 1)
  let S := T.filter (fun n : ℕ => Ω * c ≤ (n : ℝ))
  change ∑ n ∈ S, μ n ≤ (u / h) ^ d
  have huh : u ≤ h := by dsimp [h]; linarith
  have hh : 0 < h := hu.trans_le huh
  have hs : 0 ≤ s := by linarith [mul_pos hl hu]
  have hd : (d : ℝ) ≤ Ω * (c - h) :=
    Nat.floor_le (mul_nonneg hΩ.le (by dsimp [h]; linarith))
  have step (j : ℕ) (hj : Ω * h ≤ j) : μ (j+1) ≤ (u/h) * μ j := by
    have hb := birth_above hΩ hct hs hl hκ hγ hu heq j ((mul_le_mul_of_nonneg_left huh hΩ.le).trans hj)
    have denom : 0 < γ * ((j : ℝ)+1) := by positivity
    have hden : γ * (Ω * h) ≤ γ * ((j : ℝ)+1) := mul_le_mul_of_nonneg_left (by linarith) hγ.le
    calc
      μ (j+1) = μ j * oligomerBirth Ω ct s l (Ω*κ) j / (γ * (j+1)) :=
        (eq_div_iff denom.ne').mpr (hbal j).symm
      _ ≤ μ j * (Ω * (γ * u)) / (γ * (Ω * h)) :=
        div_le_div₀ (mul_nonneg (hμ j) (by positivity)) (mul_le_mul_of_nonneg_left hb (hμ j)) (by positivity) hden
      _ = (u/h) * μ j := by field_simp
  have offset {n : ℕ} (hn : n ∈ S) : d ≤ n ∧ Ω * h ≤ (↑(n-d) : ℝ) := by
    have hn' := (mem_filter.mp hn).2
    have hdn : (d : ℝ) ≤ n := by nlinarith [mul_pos hΩ hh]
    have hdn' : d ≤ n := by exact_mod_cast hdn
    refine ⟨hdn', ?_⟩
    rw [Nat.cast_sub hdn']
    nlinarith
  have translate : ∑ n ∈ S, μ (n - d) ≤ ∑ n ∈ T, μ n := by
    apply shift_mass hμ
    · intro n hn
      exact mem_range.mpr (lt_of_le_of_lt (Nat.sub_le n d) (mem_range.mp (mem_filter.mp hn).1))
    · intro a ha b hb hab
      have := (offset ha).1
      have := (offset hb).1
      change a - d = b - d at hab
      omega
  calc
    ∑ n ∈ S, μ n ≤ ∑ n ∈ S, (u/h)^d * μ (n-d) := by
      apply sum_le_sum
      intro n hn
      have hi := upper_iter (div_nonneg hu.le hh.le) step (n-d) d (offset hn).2
      simpa only [Nat.sub_add_cancel (offset hn).1] using hi
    _ = (u/h)^d * ∑ n ∈ S, μ (n-d) := (mul_sum ..).symm
    _ ≤ (u/h)^d * ∑ n ∈ T, μ n := mul_le_mul_of_nonneg_left translate (by positivity)
    _ = _ := by rw [show ∑ n ∈ T, μ n = 1 from hnorm, mul_one]

/-- For an equilibrium oligomer density u above the cutoff c, bound the stationary
mass at and below c, the escape side of the free-stock threshold s − l c. -/
theorem oligomer_escape_tail {Ω ct s l κ γ u c : ℝ} (hΩ : 0 < Ω) (hct : 0 ≤ ct)
    (hl : 0 < l) (hκ : 0 < κ) (hγ : 0 < γ) (hu : 0 < u) (hfree : 0 ≤ s - l * u)
    (heq : ct * activity κ (s - l * u) = l * (γ * u)) (hc0 : 0 ≤ c) (hc : c < u)
    (μ : ℕ → ℝ) (hμ : ∀ n, 0 ≤ μ n)
    (hnorm : ∑ n ∈ range (⌊Ω * s / l⌋₊ + 1), μ n = 1)
    (hbal : ∀ n, μ n * oligomerBirth Ω ct s l (Ω * κ) n = μ (n + 1) * (γ * (n + 1))) :
    let h := (u + c) / 2
    (∑ n ∈ (range (⌊Ω * s / l⌋₊ + 1)).filter (fun n : ℕ => (n : ℝ) ≤ Ω * c), μ n)
      ≤ (h / u) ^ ⌊Ω * (h - c)⌋₊ := by
  let h := (u+c)/2
  let d := ⌊Ω * (h-c)⌋₊
  let T := range (⌊Ω * s / l⌋₊ + 1)
  let S := T.filter (fun n : ℕ => (n : ℝ) ≤ Ω * c)
  change ∑ n ∈ S, μ n ≤ (h/u)^d
  have hh : 0 < h := by dsimp [h]; linarith
  have hhu : h ≤ u := by dsimp [h]; linarith
  have hd : (d : ℝ) ≤ Ω * (h-c) :=
    Nat.floor_le (mul_nonneg hΩ.le (by dsimp [h]; linarith))
  have step (j : ℕ) (hj : (j : ℝ) + 1 ≤ Ω * h) : μ j ≤ (h/u) * μ (j+1) := by
    have hb := birth_below hΩ hct hl hκ hfree heq j (hj.trans (mul_le_mul_of_nonneg_left hhu hΩ.le))
    have hr : γ * ((j : ℝ)+1) ≤ γ * (Ω*h) := mul_le_mul_of_nonneg_left hj hγ.le
    calc
      μ j = μ j * (Ω*(γ*u)) / (Ω*(γ*u)) := (mul_div_cancel_right₀ _ (by positivity)).symm
      _ ≤ μ j * oligomerBirth Ω ct s l (Ω*κ) j / (Ω*(γ*u)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (hμ j)) (by positivity)
      _ = μ (j+1) * (γ*(j+1)) / (Ω*(γ*u)) := by rw [hbal j]
      _ ≤ μ (j+1) * (γ*(Ω*h)) / (Ω*(γ*u)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr (hμ _)) (by positivity)
      _ = (h/u) * μ (j+1) := by field_simp
  have offset {n : ℕ} (hn : n ∈ S) : (↑(n+d) : ℝ) ≤ Ω*h := by
    have hn' := (mem_filter.mp hn).2
    push_cast
    nlinarith
  have translate : ∑ n ∈ S, μ (n+d) ≤ ∑ n ∈ T, μ n := by
    apply shift_mass hμ
    · intro n hn
      apply mem_range.mpr
      apply Nat.lt_succ_of_le
      apply Nat.le_floor
      apply (offset hn).trans
      apply (mul_le_mul_of_nonneg_left hhu hΩ.le).trans
      rw [le_div_iff₀ hl]
      nlinarith [mul_nonneg hΩ.le hfree]
    · intro a _ b _ hab
      exact Nat.add_right_cancel hab
  calc
    ∑ n ∈ S, μ n ≤ ∑ n ∈ S, (h/u)^d * μ (n+d) := by
      exact sum_le_sum fun n hn => lower_iter (div_nonneg hh.le hu.le) step n d (offset hn)
    _ = (h/u)^d * ∑ n ∈ S, μ (n+d) := (mul_sum ..).symm
    _ ≤ (h/u)^d * ∑ n ∈ T, μ n := mul_le_mul_of_nonneg_left translate (by positivity)
    _ = _ := by rw [show ∑ n ∈ T, μ n = 1 from hnorm, mul_one]

end GeneticTakeoverProof
