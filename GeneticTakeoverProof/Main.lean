module

public import GeneticTakeoverProof.Block
public import GeneticTakeoverProof.Reactor
public import GeneticTakeoverProof.Ceiling
public import GeneticTakeoverProof.Abortion
public import GeneticTakeoverProof.Stock

/-!
# Statement forms used by the Challenge (development file)
-/

@[expose] public section

open Filter Topology

namespace GeneticTakeoverProof

open GeneticTakeover

/-- Theorem 3(i) at the level of the long-template laws. -/
theorem floor_laws (ν σ : ℝ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    race σ q ≤ q ∧ psiU ν σ q ≤ q :=
  ⟨race_le hq0 hq1, psiU_le_fidelity ν σ hq0 hq1⟩

/-- Theorem 3(i): an unprotected master needs fidelity above one half. -/
theorem half_le_qU {ν : ℝ} (hν : 1 < ν) (σ : ℝ) : 1 / 2 ≤ qU ν σ ∧ 1 / 2 ≤ qUInert ν :=
  ⟨half_le_critical (fun _ hq => psiU_le_fidelity ν σ hq.1 hq.2) (psiU_one_gt hν σ),
    half_le_critical (fun _ hq => psiUInert_le_fidelity ν hq.1 hq.2) (psiUInert_one_gt hν)⟩

/-- Theorem 3(iii): the neutral-mutant critical fidelity. -/
theorem neutral_critical_limit :
    (∀ ν, 1 < ν → (19 - Real.sqrt 241) / 6 ≤ qU ν 1) ∧
      Tendsto (fun ν => qU ν 1) atTop (𝓝 ((19 - Real.sqrt 241) / 6)) :=
  ⟨fun _ hν => qNeutral_le_qU hν, tendsto_qU_neutral⟩

/-- The Dirichlet problem of the comparison chain has a solution, with value `C_K(q)` at `1`. -/
theorem dirichlet_exists {K : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hK : 1 ≤ K) :
    ∃ h : ℕ → ℝ, h 0 = 0 ∧ h K = 1 ∧ Harmonic K (upProb K q) h ∧ h 1 = ceiling K q :=
  ⟨scaleFn K q, scaleFn_dirichlet hq0 hq1 hK⟩

/-- Every solution of the Dirichlet problem has value `C_K(q)` at `1`. -/
theorem dirichlet_value {K : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hK : 1 ≤ K) {h : ℕ → ℝ}
    (h0 : h 0 = 0) (hKv : h K = 1) (hh : Harmonic K (upProb K q) h) : h 1 = ceiling K q :=
  (dirichlet_unique hq0 hq1 hK h0 hKv hh).2

end GeneticTakeoverProof
