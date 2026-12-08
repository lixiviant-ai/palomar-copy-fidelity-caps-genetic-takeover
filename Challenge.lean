module

public import Mathlib

/-!
# Copy fidelity caps genetic takeover: statements

Definitions and principal formula-level results of the manuscript *Copy Fidelity Caps Genetic
Takeover When a Template's Errors Can Replace It* (Paper II of the origin-of-life series). The
long-template laws of two positions (`S`, `Ξ`, `Ψ_*`, `Ψ_prot`), the Euler–Lotka rates of a reactor, the abortion rate equation `Φ`,
the finite-`K` ceiling `C_K` and the sequestration flux `J_seq` are defined explicitly below.

Formalized: the closed forms and one-sided limits of `S`; the fidelity floor for every
compositional chain (first-step inequalities over an arbitrary substochastic kernel) and for the
laws; its sharpness and the neutral-mutant critical fidelity `(19 - √241)/6`; monotonicity; the
exact throughput windows for `σ = 3/2, 2, ≥ 3, ∞` and their absence for `σ = 1`; the rate
comparisons of junk takeover, the seeding root and the finite-length error threshold; the
monotonicity of the abortion rates; `C_K` as the unique solution of the comparison chain's
Dirichlet problem, the interior comparison and finite-horizon hitting bound; the quasispecies share and the duplex
rates; the starvation, sequestration and window formulas; and a normalized, log-concave law
that balances every birth and death edge of the finite-stock oligomer chain. The stationary
probability on the far side of a fixed washout threshold has explicit exponential bounds in volume.

Not formalized (conventional derivations in the manuscript): that the stochastic and fluid models
reduce to these formulas (the exact decomposition and its long-template limit, the time change
and renewal limits, the branching approximations, the supermartingale comparison for the full
reactor, the mean-field reductions and the integral expression for the large-volume rate).
-/

@[expose] public section

open Finset Real

namespace GeneticTakeover

/-! ### Two positions: the long-template laws -/

/-- Compositional divisions (at times `1, 2, …`) strictly before the master's `j`th completion
(at time `j/x`), when the master completes `x` copies per compositional period. -/
noncomputable def divBefore (x : ℝ) (j : ℕ) : ℕ :=
  Set.ncard {g : ℕ | 1 ≤ g ∧ (g : ℝ) * x < j}

/-- A division coincides with the master's `j`th completion. -/
def Tie (x : ℝ) (j : ℕ) : Prop := ∃ g : ℕ, 1 ≤ g ∧ (g : ℝ) * x = j

open Classical in
/-- `E 2^{-Δ_j}`: each earlier division displaces the master with probability `1/2`, and a
coincident division is counted with probability `1/2`. -/
noncomputable def weight (x : ℝ) (j : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ divBefore x j * (if Tie x j then 3 / 4 else 1)

/-- The long-template series `S(x, y) = Σ_{j ≥ 1} y^{j-1} E 2^{-Δ_j}`. -/
noncomputable def S (x y : ℝ) : ℝ := ∑' j : ℕ, y ^ j * weight x (j + 1)

/-- `⌈jd/p⌉ - 1`: divisions strictly before completion `j` just above throughput `p/d`. -/
def Dplus (p d j : ℕ) : ℕ := (j * d - 1) / p

/-- `⌊jd/p⌋`: divisions before completion `j` just below throughput `p/d`. -/
def Dminus (p d j : ℕ) : ℕ := j * d / p

/-- One period of `p` terms divided by `1 - y^p 2^{-d}`. -/
noncomputable def blockS (D : ℕ → ℕ) (p d : ℕ) (y : ℝ) : ℝ :=
  (∑ j ∈ range p, y ^ j * (1 / 2 : ℝ) ^ D (j + 1)) / (1 - y ^ p * (1 / 2 : ℝ) ^ d)

/-- The block sum `S(x^-, y)` at `x = p/d`. -/
noncomputable def Sm (p d : ℕ) (y : ℝ) : ℝ := blockS (Dminus p d) p d y

/-- The block sum `S(x^+, y)` at `x = p/d`. -/
noncomputable def Sp (p d : ℕ) (y : ℝ) : ℝ := blockS (Dplus p d) p d y

/-- The average of the two block sums. -/
noncomputable def St (p d : ℕ) (y : ℝ) : ℝ := (Sm p d y + Sp p d y) / 2

/-- The master's chance `Ξ` of winning a fresh race against a mutant that completes `σ` times
more slowly: `Ξ = (q/2) A / (1 - (1-q) A / 2)` with `A = S(σ, q/2)`. -/
noncomputable def race (σ q : ℝ) : ℝ := q / 2 * S σ (q / 2) / (1 - (1 - q) * S σ (q / 2) / 2)

/-- The unprotected master's fixation law given the race value `Ξ`. -/
noncomputable def lawU (ν Ξ q : ℝ) : ℝ := (q / 2 + (1 - q) / 2 * Ξ) * S ν (q / 2)

/-- `Ψ_*^∞`: unprotected master, throughput `ν`, mutant slowdown `σ`, fidelity `q`. -/
noncomputable def psiU (ν σ q : ℝ) : ℝ := lawU ν (race σ q) q

/-- `Ψ_*^∞` with inert mutants (`σ = ∞`, so `Ξ = q`). -/
noncomputable def psiUInert (ν q : ℝ) : ℝ := lawU ν q q

/-- `Ψ_prot^∞`: the protected master of Paper I. -/
noncomputable def psiP (ν q : ℝ) : ℝ := q / 2 * S ν (1 - q / 2)

/-- The critical fidelity of a law: the infimum of the fidelities in `[0, 1]` at which it
exceeds `1/2`. -/
noncomputable def critical (f : ℝ → ℝ) : ℝ := sInf {q : ℝ | q ∈ Set.Icc (0 : ℝ) 1 ∧ 1 / 2 < f q}

/-- `q_u(ν, σ)`. -/
noncomputable def qU (ν σ : ℝ) : ℝ := critical (psiU ν σ)

/-- `q_u(ν, ∞)`. -/
noncomputable def qUInert (ν : ℝ) : ℝ := critical (psiUInert ν)

/-- `q_p(ν)`. -/
noncomputable def qP (ν : ℝ) : ℝ := critical (psiP ν)

/-! ### Many positions -/

/-- Compartment rate: one division per unit time. -/
noncomputable def rateC : ℝ := log 2

/-- Long-template master rate. -/
noncomputable def rateM (ν q : ℝ) : ℝ := ν * log (1 + q)

/-- Long-template junk rate. -/
noncomputable def rateU (ν σ : ℝ) : ℝ := ν * log 2 / σ

/-- Probability that a master attempt completes before a resident compartment is removed. -/
noncomputable def thetaM (ν : ℝ) : ℝ := (2 : ℝ) ^ (-(1 / ν))

/-- Probability that a junk attempt completes before a resident compartment is removed. -/
noncomputable def thetaU (ν σ : ℝ) : ℝ := (2 : ℝ) ^ (-(σ / ν))

/-- Extinction probability of a lineage with geometric offspring, `P(N ≥ j) = θ^j`. -/
noncomputable def extinct (θ : ℝ) : ℝ := min 1 ((1 - θ) / θ)

/-- The extinction equation of a single master seeded into a compositional reactor. -/
noncomputable def seedQuad (θ q eU e : ℝ) : ℝ :=
  θ * q * e ^ 2 - (1 - θ * (1 - q) * eU) * e + (1 - θ)

/-- Error threshold at template length `k`. -/
noncomputable def qcat (σ : ℝ) (k : ℕ) : ℝ := (1 + ((2 : ℝ) ^ (1 / (k : ℝ)) - 1) / σ) ^ k - 1

/-- `Φ(β, x) = log x + x + log(1 - e^{-(β+x)}) - log(β + x)`. -/
noncomputable def Phi (β x : ℝ) : ℝ := log x + x + log (1 - exp (-(β + x))) - log (β + x)

/-! ### From two positions to a reactor -/

/-- Up-probability of the comparison chain with `n` masters among `K` positions. -/
noncomputable def upProb (K : ℕ) (q : ℝ) (n : ℕ) : ℝ :=
  q * ((K : ℝ) - n) / (q * ((K : ℝ) - n) + (1 - q) * n)

/-- The first-step equation of a birth–death chain on `{0, …, K}` at every interior state. -/
def Harmonic (K : ℕ) (p : ℕ → ℝ) (h : ℕ → ℝ) : Prop :=
  ∀ n, n + 1 < K → h (n + 1) = p (n + 1) * h (n + 2) + (1 - p (n + 1)) * h n

/-- The ceiling `C_K(q)`. -/
noncomputable def ceiling (K : ℕ) (q : ℝ) : ℝ :=
  (∑ j ∈ range K, ((1 - q) / q) ^ j / ((K - 1).choose j : ℝ))⁻¹

/-- Master share of a winning quasispecies in terms of the junk renewal factor `g`. -/
noncomputable def shareM (q g : ℝ) : ℝ := q * (1 - 2 * g) / (1 - (1 + q) * g)

/-- The junk renewal factor at template length `k`. -/
noncomputable def gK (σ q : ℝ) (k : ℕ) : ℝ := ((1 + σ * ((1 + q) ^ (1 / (k : ℝ)) - 1)) ^ k)⁻¹

/-- Master rate when faithful products stay paired with probability `pok` and unfaithful ones
with probability `perr`. -/
noncomputable def rateDuplex (ν q pok perr : ℝ) : ℝ :=
  ν * log (1 + q - 2 * q * pok - (1 - q) * perr)

/-! ### A finite stock -/

/-- Activity of a free stock `m` with Michaelis constant `Km`. -/
noncomputable def activity (Km m : ℝ) : ℝ := m / (m + Km)

/-- Probability of hitting `K` within a finite jump budget, from its absorbing boundary
values and the nearest-neighbour first-step recursion on `1,…,K−1`. -/
noncomputable def fixationBy (K : ℕ) (p : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, n => if n = K then 1 else 0
  | t + 1, n => if n = K then 1 else if 0 < n ∧ n < K then
      p n * fixationBy K p t (n + 1) + (1 - p n) * fixationBy K p t (n - 1) else 0

/-- With one oligomer using `l0` units, the uncapped birth formula applies below the last
feasible count. Counts above the capacity are outside the chain and have zero birth rate. -/
noncomputable def oligomerBirth (Ω ct s0 l0 Km : ℝ) (n : ℕ) : ℝ :=
  if n < ⌊Ω * s0 / l0⌋₊ then Ω * ct * activity Km (Ω * s0 - l0 * n) / l0 else 0

/-- Template-to-compartment speed ratio under selective activity, `c = 2ℓ + p`. -/
noncomputable def nuSel (ν₀ b c ω : ℝ) : ℝ := ν₀ * (ω * (b - c)) / (b * ω - c)

/-- Flux into aborted oligomers of one copying template. -/
noncomputable def Jseq (v β : ℝ) : ℝ := v * (1 - β / (exp β - 1))

/-- The mean-field balance of the free stock. -/
noncomputable def balance (Km NJ γ m : ℝ) : ℝ := m + NJ * activity Km m / γ

/-- The critical recycling rate as a function of the abortion probability. -/
noncomputable def gammaCrit (NT v c ωc S0 mc α : ℝ) : ℝ := NT * Jseq v (c * α) * ωc / (S0 - mc)

open Filter Topology Set

/-- Theorem 2: at integer throughput `n`,
`S(n,y) = [(1-y^{n-1})/(1-y) + (3/4) y^{n-1}] / (1 - y^n/2)`. -/
theorem S_nat {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    S n y = ((1 - y ^ (n - 1)) / (1 - y) + 3 / 4 * y ^ (n - 1)) / (1 - y ^ n / 2) := by
  sorry

/-- Theorem 2: at rational throughput `p/d` (any representation), `S` is the average of the
two block sums. -/
theorem S_rat {p d : ℕ} (hp : 0 < p) (hd : 0 < d) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    S ((p : ℝ) / d) y = St p d y := by
  sorry

/-- Theorem 2: the left limit `S(x^-, y)` at `x = p/d` is the block sum with `⌊jd/p⌋`. -/
theorem tendsto_S_left {p d : ℕ} (hp : 0 < p) (hd : 0 < d) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    Tendsto (fun x => S x y) (𝓝[<] ((p : ℝ) / d)) (𝓝 (Sm p d y)) := by
  sorry

/-- Theorem 2: the right limit `S(x^+, y)` at `x = p/d` is the block sum with `⌈jd/p⌉ - 1`. -/
theorem tendsto_S_right {p d : ℕ} (hp : 0 < p) (hd : 0 < d) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    Tendsto (fun x => S x y) (𝓝[>] ((p : ℝ) / d)) (𝓝 (Sp p d y)) := by
  sorry

/-- Theorem 3(i), for every compositional chain: any solution of the race's first-step
inequalities over a substochastic kernel obeys `Ξ ≤ q`. -/
theorem race_le_fidelity_chain {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : ι → ι → ℝ) (hP : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j ≤ 1)
    (h : ι → ℝ) (i0 : ι) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hh : ∀ i, h i ≤ ∑ j, P i j * (q / 2 + q / 2 * h j + (1 - q) / 2 * h i0)) :
    ∀ i, h i ≤ q := by
  sorry

/-- Theorem 3(i), for every compositional chain: with `0 ≤ Ξ ≤ q`, any solution of the
unprotected master's first-step inequalities obeys `Ψ_* ≤ q` at every state. -/
theorem master_le_fidelity_chain {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : ι → ι → ℝ) (hP : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j ≤ 1)
    (ψ : ι → ℝ) (q Ξ : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hΞ0 : 0 ≤ Ξ) (hΞq : Ξ ≤ q)
    (hψ : ∀ i, ψ i ≤ ∑ j, P i j * ((q / 2 + (1 - q) / 2 * Ξ) + q / 2 * ψ j)) :
    ∀ i, ψ i ≤ q := by
  sorry

/-- Theorem 3(i) for the long-template laws: `Ξ^∞ ≤ q` and `Ψ_*^∞ ≤ q`. -/
theorem floor_laws (ν σ : ℝ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    race σ q ≤ q ∧ psiU ν σ q ≤ q := by
  sorry

/-- Theorem 3(i): an unprotected master never has the better chance at `q ≤ 1/2`, so its critical
fidelity is at least `1/2`. -/
theorem half_le_qU {ν : ℝ} (hν : 1 < ν) (σ : ℝ) : 1 / 2 ≤ qU ν σ ∧ 1 / 2 ≤ qUInert ν := by
  sorry

/-- Theorem 3(ii): the floor is sharp, `Ψ_*^∞ → q` as `ν → ∞` and `σ → ∞`. -/
theorem tendsto_psiU_fidelity {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Tendsto (fun p : ℝ × ℝ => psiU p.1 p.2 q) (atTop ×ˢ atTop) (𝓝 q) := by
  sorry

/-- Theorem 3(iii): with neutral mutants `Ξ^∞ = 3q/(5+q)`. -/
theorem race_neutral {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : race 1 q = 3 * q / (5 + q) := by
  sorry

/-- Theorem 3(iii): with neutral mutants the critical fidelity is at least `(19 - √241)/6` and
tends to it as `ν → ∞`. -/
theorem neutral_critical_limit :
    (∀ ν, 1 < ν → (19 - Real.sqrt 241) / 6 ≤ qU ν 1) ∧
      Tendsto (fun ν => qU ν 1) atTop (𝓝 ((19 - Real.sqrt 241) / 6)) := by
  sorry

/-- Theorem 3(iv): the protected master wins almost surely as `ν → ∞`, at every `q > 0`. -/
theorem tendsto_psiP_one {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    Tendsto (fun ν => psiP ν q) atTop (𝓝 1) := by
  sorry

/-- Theorem 3(iv): at `ν = 2`, `q = 1/2`, `Ψ_prot^∞ = 25/46`, while `Ψ_*^∞ ≤ 1/2`. -/
theorem protected_beats_floor (σ : ℝ) :
    psiP 2 (1 / 2) = 25 / 46 ∧ psiU 2 σ (1 / 2) ≤ 1 / 2 := by
  sorry

/-- Theorem 4(i): `S` is nondecreasing in the throughput. -/
theorem S_mono_x {x x' : ℝ} (hx : 0 < x) (hxx : x ≤ x') {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    S x y ≤ S x' y := by
  sorry

/-- Theorem 4(i): `S` is nondecreasing in `y`. -/
theorem S_mono_y (x : ℝ) {y y' : ℝ} (hy0 : 0 ≤ y) (hyy : y ≤ y') (hy1 : y' < 1) :
    S x y ≤ S x y' := by
  sorry

/-- Theorem 4(i): `Ψ_*^∞` is nondecreasing in `q`. -/
theorem psiU_mono_q (ν σ : ℝ) : MonotoneOn (psiU ν σ) (Set.Icc 0 1) := by
  sorry

/-- Theorem 4(i): `Ψ_*^∞` is nondecreasing in `ν`. -/
theorem psiU_mono_nu {ν ν' : ℝ} (hν : 0 < ν) (hνν : ν ≤ ν') (σ : ℝ) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) : psiU ν σ q ≤ psiU ν' σ q := by
  sorry

/-- Theorem 4(i): `Ψ_*^∞` is nondecreasing in `σ`. -/
theorem psiU_mono_sigma (ν : ℝ) {σ σ' : ℝ} (hσ : 0 < σ) (hσσ : σ ≤ σ') {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) : psiU ν σ q ≤ psiU ν σ' q := by
  sorry

/-- Theorem 4(i): `Ψ_prot^∞` is nondecreasing in `q`. -/
theorem psiP_mono_q {ν : ℝ} (hν : 0 < ν) : MonotoneOn (psiP ν) (Set.Icc 0 1) := by
  sorry

/-- Theorem 4(i): `Ψ_prot^∞` is nondecreasing in `ν`. -/
theorem psiP_mono_nu {ν ν' : ℝ} (hν : 0 < ν) (hνν : ν ≤ ν') {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    psiP ν q ≤ psiP ν' q := by
  sorry

/-- Theorem 4(ii), `σ = 2`: removing protection helps exactly for `1 < ν ≤ 4/3`. -/
theorem window_sigma_two :
    (∀ ν, 1 < ν → ν ≤ 4 / 3 → qU ν 2 < qP ν) ∧ (∀ ν, 4 / 3 < ν → qP ν < qU ν 2) := by
  sorry

/-- Theorem 4(ii), `σ = 3/2`: removing protection helps exactly for `1 < ν < 5/4`. -/
theorem window_sigma_three_halves :
    (∀ ν, 1 < ν → ν < 5 / 4 → qU ν (3 / 2) < qP ν) ∧ (∀ ν, 5 / 4 ≤ ν → qP ν < qU ν (3 / 2)) := by
  sorry

/-- Theorem 4(ii), every `σ ≥ 3`: removing protection helps exactly for `1 < ν < 3/2`. -/
theorem window_sigma_ge_three {σ : ℝ} (hσ : 3 ≤ σ) :
    (∀ ν, 1 < ν → ν < 3 / 2 → qU ν σ < qP ν) ∧ (∀ ν, 3 / 2 ≤ ν → qP ν < qU ν σ) := by
  sorry

/-- Theorem 4(ii), `σ = ∞`: removing protection helps exactly for `1 < ν < 3/2`. -/
theorem window_inert :
    (∀ ν, 1 < ν → ν < 3 / 2 → qUInert ν < qP ν) ∧ (∀ ν, 3 / 2 ≤ ν → qP ν < qUInert ν) := by
  sorry

/-- Theorem 4(iii): with neutral mutants removing protection never helps. -/
theorem no_window_neutral : ∀ ν, 1 < ν → qP ν < qU ν 1 := by
  sorry

/-- Theorem 4(iv): at `ν = 5/4`, `σ = ∞`, `q = 31/50` only the unprotected master has the
better chance. -/
theorem window_witness : 1 / 2 < psiUInert (5 / 4) (31 / 50) ∧ psiP (5 / 4) (31 / 50) < 1 / 2 := by
  sorry

/-- Junk takeover (i): junk has the strictly largest rate iff `ν > σ` and `q < 2^{1/σ} - 1`. -/
theorem junk_top_iff {ν σ q : ℝ} (hν : 0 < ν) (hσ : 0 < σ) (hq : 0 ≤ q) :
    (rateC < rateU ν σ ∧ rateM ν q < rateU ν σ) ↔ (σ < ν ∧ q < (2 : ℝ) ^ (1 / σ) - 1) := by
  sorry

/-- Junk takeover (ii): if `σ < ν`, junk lineages survive with positive probability and a single
master's extinction equation has a root in `(0, 1)`, whatever the master's fidelity. -/
theorem seeding {ν σ q : ℝ} (hν : 0 < ν) (hσ : 0 < σ) (hσν : σ < ν) (hq1 : q < 1) :
    extinct (thetaU ν σ) < 1 ∧
      ∃ e ∈ Ioo (0 : ℝ) 1, seedQuad (thetaM ν) q (extinct (thetaU ν σ)) e = 0 := by
  sorry

/-- Junk takeover (iii): if `σ ≤ 1`, junk outgrows the master at every `q < 1`. -/
theorem junk_beats_master_of_neutral {ν σ q : ℝ} (hν : 0 < ν) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q < 1) : rateM ν q < rateU ν σ := by
  sorry

/-- Junk takeover (iv): if `ν/σ < 1 < ν` and `q < 2^{1/ν} - 1`, compartments have the largest
rate. -/
theorem compartments_clear {ν σ q : ℝ} (hσ : 0 < σ) (hνσ : ν / σ < 1) (hν : 1 < ν) (hq0 : 0 ≤ q)
    (hq : q < (2 : ℝ) ^ (1 / ν) - 1) : rateM ν q < rateC ∧ rateU ν σ < rateC := by
  sorry

/-- Error threshold at `k = 1`: Eigen's `1/σ`. -/
theorem qcat_one (σ : ℝ) : qcat σ 1 = 1 / σ := by
  sorry

/-- For `σ ≥ 1` the length-`k` threshold is at least the long-template threshold. -/
theorem qcat_ge_long {σ : ℝ} (k : ℕ) (hσ : 1 ≤ σ) (hk : 1 ≤ k) :
    (2 : ℝ) ^ (1 / σ) - 1 ≤ qcat σ k := by
  sorry

/-- The length-`k` threshold tends to `2^{1/σ} - 1`. -/
theorem tendsto_qcat {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (qcat σ) atTop (𝓝 ((2 : ℝ) ^ (1 / σ) - 1)) := by
  sorry

/-- Abortion: each rate equation `Φ(β, x) = t` has exactly one positive root. -/
theorem Phi_existsUnique {β : ℝ} (hβ : 0 ≤ β) (t : ℝ) : ∃! x, 0 < x ∧ Phi β x = t := by
  sorry

/-- Abortion (i): the master rate (`Φ(cα, x_M) = -c`) is strictly increasing in `α`. -/
theorem xM_lt_of_lt {c α₁ α₂ x₁ x₂ : ℝ} (hc : 0 < c) (hα₁ : 0 ≤ α₁) (h : α₁ < α₂)
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (h₁ : Phi (c * α₁) x₁ = -c) (h₂ : Phi (c * α₂) x₂ = -c) :
    x₁ < x₂ := by
  sorry

/-- Abortion (i): the junk rate (`Φ(cα, x_U) = -cα`) is strictly decreasing in `α`. -/
theorem xU_lt_of_lt {c α₁ α₂ x₁ x₂ : ℝ} (hc : 0 < c) (hα₁ : 0 ≤ α₁) (h : α₁ < α₂)
    (hx₁ : 0 < x₁) (h₁ : Phi (c * α₁) x₁ = -(c * α₁))
    (h₂ : Phi (c * α₂) x₂ = -(c * α₂)) : x₂ < x₁ := by
  sorry

/-- Abortion (ii): at `α = 1`, `x_M = x_U` and `x_M > log(1 + e^{-c})`. -/
theorem abortion_full {c xM xU : ℝ} (hc : 0 < c) (hxM : 0 < xM) (hxU : 0 < xU)
    (hM : Phi (c * 1) xM = -c) (hU : Phi (c * 1) xU = -(c * 1)) :
    xM = xU ∧ log (1 + exp (-c)) < xM := by
  sorry

/-- Abortion (iii): with `σ = 1` junk is faster than the master at every `α < 1`. -/
theorem junk_wins_neutral {c α xM xU : ℝ} (hc : 0 < c) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hxU : 0 < xU) (hM : Phi (c * α) xM = -c) (hU : Phi (c * α) xU = -(c * α)) :
    xM < xU := by
  sorry

/-- Abortion (iii): for `σ > 1` the master beats junk at `α = 1`. -/
theorem master_beats_junk_full {c σ xM xU : ℝ} (hc : 0 < c) (hσ : 1 < σ) (hxM : 0 < xM)
    (hxU : 0 < xU) (hM : Phi (c * 1) xM = -c) (hU : Phi (c * 1) xU = -(c * 1)) : xU / σ < xM := by
  sorry

/-- Abortion (iii): the abortion probabilities at which the master beats junk form an up-set. -/
theorem master_beats_junk_upward {c σ α₁ α₂ x₁ x₂ y₁ y₂ : ℝ} (hc : 0 < c) (hσ : 0 < σ)
    (hα₁ : 0 ≤ α₁) (h : α₁ < α₂) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hy₁ : 0 < y₁)
    (hM₁ : Phi (c * α₁) x₁ = -c) (hM₂ : Phi (c * α₂) x₂ = -c)
    (hU₁ : Phi (c * α₁) y₁ = -(c * α₁)) (hU₂ : Phi (c * α₂) y₂ = -(c * α₂))
    (hwin : y₁ / σ < x₁) : y₂ / σ < x₂ := by
  sorry

/-- Abortion (v): clustered mismatches give `α_eff = 1 - E(1-α)^m ≥ α`. -/
theorem alpha_eff_ge {s : Finset ℕ} {w : ℕ → ℝ} (hw : ∀ m ∈ s, 0 ≤ w m) (hsum : ∑ m ∈ s, w m = 1)
    (hm : ∀ m ∈ s, 1 ≤ m) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    α ≤ 1 - ∑ m ∈ s, w m * (1 - α) ^ m := by
  sorry

/-- Finite-`K` ceiling: the comparison chain's Dirichlet problem has a solution, with value
`C_K(q)` at `1`. -/
theorem dirichlet_exists {K : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hK : 1 ≤ K) :
    ∃ h : ℕ → ℝ, h 0 = 0 ∧ h K = 1 ∧ Harmonic K (upProb K q) h ∧ h 1 = ceiling K q := by
  sorry

/-- Finite-`K` ceiling: every solution of the Dirichlet problem has value `C_K(q)` at `1`. -/
theorem dirichlet_value {K : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hK : 1 ≤ K) {h : ℕ → ℝ}
    (h0 : h 0 = 0) (hKv : h K = 1) (hh : Harmonic K (upProb K q) h) : h 1 = ceiling K q := by
  sorry

/-- Finite-`K` ceiling: a birth–death chain whose up-probabilities are at most those of the
comparison chain on `0 < n < K` reaches `K` from `1` with probability at most `C_K(q)`. -/
theorem dominated_le_ceiling {K : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hK : 1 ≤ K) {p : ℕ → ℝ}
    (hp0 : ∀ n, 0 < n → n < K → 0 ≤ p n)
    (hp : ∀ n, 0 < n → n < K → p n ≤ upProb K q n)
    {g : ℕ → ℝ} (g0 : g 0 = 0) (gK : g K = 1) (hg : Harmonic K p g) : g 1 ≤ ceiling K q := by
  sorry

/-- Eventual fixation from one master is bounded by `C_K(q)`. The hitting probability is
the supremum of finite-horizon first-step iterates, with absorption at zero and at capacity. -/
theorem fixation_sup_le_ceiling {K : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hK : 1 ≤ K)
    {p : ℕ → ℝ} (hp0 : ∀ n, 0 < n → n < K → 0 ≤ p n)
    (hp : ∀ n, 0 < n → n < K → p n ≤ upProb K q n) :
    (⨆ t : ℕ, fixationBy K p t 1) ≤ ceiling K q := by
  sorry

/-- Finite-`K` ceiling: `C_2(q) = q`. -/
theorem ceiling_two {q : ℝ} (hq : 0 < q) : ceiling 2 q = q := by
  sorry

/-- Finite-`K` ceiling: `C_K(q) ≤ (q/(1-q))^{K-1}`. -/
theorem ceiling_le_pow {K : ℕ} (hK : 1 ≤ K) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ceiling K q ≤ (q / (1 - q)) ^ (K - 1) := by
  sorry

/-- Finite-`K` ceiling: `C_K(q) → 1`, `1/2`, `0` for `q > 1/2`, `q = 1/2`, `q < 1/2`. -/
theorem tendsto_ceiling {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (1 / 2 < q → Tendsto (fun K => ceiling K q) atTop (𝓝 1)) ∧
      (q = 1 / 2 → Tendsto (fun K => ceiling K q) atTop (𝓝 (1 / 2))) ∧
      (q < 1 / 2 → Tendsto (fun K => ceiling K q) atTop (𝓝 0)) := by
  sorry

/-- Master share: for long templates `x_M^* → q(A-2)/(A-1-q)`, `A = (1+q)^σ`. -/
theorem tendsto_share {σ q : ℝ} (hσ : 0 ≤ σ) (hq : 0 ≤ q) (hA : (1 + q) ^ σ ≠ 1 + q) :
    Tendsto (fun k => shareM q (gK σ q k)) atTop
      (𝓝 (q * ((1 + q) ^ σ - 2) / ((1 + q) ^ σ - 1 - q))) := by
  sorry

/-- Master share from the junk-to-master birth-flow ratio. -/
theorem share_of_ratio {q A : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hA : 2 < A) :
    1 / (1 + (1 - q) / q * ((A - 1) / (A - 2))) = q * (A - 2) / (A - 1 - q) := by
  sorry

/-- The master beats its junk iff `(1+q)^σ > 2`. -/
theorem rateU_lt_rateM_iff {ν σ q : ℝ} (hν : 0 < ν) (hσ : 0 < σ) (hq : 0 ≤ q) :
    rateU ν σ < rateM ν q ↔ 2 < (1 + q) ^ σ := by
  sorry

/-- Master share: `0 < x_M^* < q`, and `x_M^* < 1/2` whenever `q ≤ 1/2`. -/
theorem share_bounds {q A : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hA : 2 < A) :
    0 < q * (A - 2) / (A - 1 - q) ∧ q * (A - 2) / (A - 1 - q) < q ∧
      (q ≤ 1 / 2 → q * (A - 2) / (A - 1 - q) < 1 / 2) := by
  sorry

/-- Paired copies: the duplex rate solves the Euler–Lotka equation. -/
theorem duplex_euler_lotka {ν q pok perr : ℝ} (hν : 0 < ν) (hq : 0 < q) (hok : pok < 1)
    (hs : 0 ≤ 1 - q * pok - (1 - q) * perr) :
    let s := 1 - q * pok - (1 - q) * perr
    let z := exp (-(rateDuplex ν q pok perr / ν))
    q * (1 - pok) * z / (1 - s * z) = 1 := by
  sorry

/-- Paired copies (i): symmetric retention. -/
theorem duplex_symmetric {ν q w : ℝ} (hν : 0 < ν) (hq : 0 ≤ q) (hw1 : w < 1) :
    rateDuplex ν q w w = ν * log ((1 + q) * (1 - w)) ∧
      (0 < rateDuplex ν q w w ↔ w / (1 - w) < q) ∧
      (q ≤ w / (1 - w) → rateDuplex ν q w w < rateC) := by
  sorry

/-- Paired copies (ii): only mismatched products retained. -/
theorem duplex_mismatch_only {ν q w : ℝ} (hν : 0 < ν) (hw : 0 ≤ w)
    (hpos : 0 < 1 + q - (1 - q) * w) :
    0 < rateDuplex ν q 0 w ↔ w / (1 + w) < q := by
  sorry

/-- Paired copies (iii): every mismatched product retained. -/
theorem duplex_all_mismatches {q : ℝ} (hq : 0 < q) :
    (∀ ν, rateDuplex ν q 0 1 = ν * log (2 * q)) ∧
      ((∃ ν, 0 < ν ∧ rateC < rateDuplex ν q 0 1) ↔ 1 / 2 < q) := by
  sorry

/-- Clock (i): a common activity factor leaves every jump probability unchanged. -/
theorem uniform_jump_invariant {ι : Type*} (s : Finset ι) (r : ι → ℝ) {ω : ℝ} (hω : ω ≠ 0)
    (i : ι) : ω * r i / ∑ j ∈ s, ω * r j = r i / ∑ j ∈ s, r j := by
  sorry

/-- Clock (ii): the exact growth rate `bω - 2ℓ - p` on the polarized ray. -/
theorem ray_growth_exact {b ω ℓ p h s : ℝ} (hp : 0 < p)
    (hs : (h - 1) / 2 * s ^ 2 = p * ((h - 1) / 2 * p - 2 * ℓ - 2 * h / p)) :
    (b * ω * p + 2 * h - (h + 1) / 2 * p ^ 2 + (h - 1) / 2 * s ^ 2) / p = b * ω - 2 * ℓ - p := by
  sorry

/-- Clock (ii): `ω_crit = 17/20` and `m_crit = (17/3) K_m` for the benchmark chemistry. -/
theorem benchmark_threshold {Km m : ℝ} (hKm : 0 < Km) (hm : 0 ≤ m) :
    (2 * (1 / 8 : ℝ) + 4) / 5 = 17 / 20 ∧ (activity Km m ≤ 17 / 20 ↔ m ≤ 17 / 3 * Km) := by
  sorry

/-- Clock (iii): the fixed-volume polarized equilibrium `p = bω - 2ℓ`, `d² = Z`. -/
theorem fixed_volume_equilibrium {b ω ℓ h d : ℝ} (hh : 1 < h)
    (hd : d ^ 2 = (b * ω - 2 * ℓ) ^ 2 - 4 * (ℓ * (b * ω - 2 * ℓ) + h) / (h - 1)) :
    d * (b * ω - 2 * ℓ - (b * ω - 2 * ℓ)) = 0 ∧
      b * ω * (b * ω - 2 * ℓ) - (h + 1) / 2 * (b * ω - 2 * ℓ) ^ 2 + (h - 1) / 2 * d ^ 2 + 2 * h
        = 0 := by
  sorry

/-- Clock (iv): `ν(ω) ≥ ν₀` and `ν(ω) → ∞` as `ω ↓ ω_crit`. -/
theorem throughput_amplification {ν₀ b c : ℝ} (hν : 0 < ν₀) (hc : 0 < c) (hcb : c < b) :
    (∀ ω, ω ≤ 1 → c < b * ω → ν₀ ≤ nuSel ν₀ b c ω) ∧
      Tendsto (nuSel ν₀ b c) (𝓝[>] (c / b)) atTop := by
  sorry

/-- Washout (i): renewal-reward form of `J_seq` with an exponential abort point. -/
theorem Jseq_renewal {v β : ℝ} (hβ : 0 < β) :
    Jseq v β = v * (∫ t in (0 : ℝ)..1, t * (β * exp (-(β * t)))) /
      ((∫ t in (0 : ℝ)..1, t * (β * exp (-(β * t)))) + exp (-β)) := by
  sorry

/-- Washout (i): `0 < J_seq`. -/
theorem Jseq_pos {v β : ℝ} (hv : 0 < v) (hβ : 0 < β) : 0 < Jseq v β := by
  sorry

/-- Washout (i): `J_seq < v`. -/
theorem Jseq_lt {v β : ℝ} (hv : 0 < v) (hβ : 0 < β) : Jseq v β < v := by
  sorry

/-- Washout (i): `J_seq` is strictly increasing in `β`. -/
theorem Jseq_strictMonoOn {v : ℝ} (hv : 0 < v) : StrictMonoOn (Jseq v) (Ioi 0) := by
  sorry

/-- Washout (ii): the stationary stock is unique and positive, and washout holds iff
`γ < γ_crit`. -/
theorem washout {Km NJ γ S0 mc : ℝ} (hKm : 0 < Km) (hNJ : 0 ≤ NJ) (hγ : 0 < γ) (hS0 : 0 < S0) :
    (∃! m, 0 ≤ m ∧ balance Km NJ γ m = S0) ∧
      (∀ m, 0 ≤ m → balance Km NJ γ m = S0 → 0 < m ∧
        (0 ≤ mc → mc < S0 → (m < mc ↔ γ < NJ * activity Km mc / (S0 - mc)))) := by
  sorry

/-- The abortion–sequestration window. -/
theorem abortion_window {NT v c ωc S0 mc αmin γ : ℝ} (hN : 0 < NT) (hv : 0 < v) (hc : 0 < c)
    (hωc : 0 < ωc) (hS : mc < S0) (hmin : 0 < αmin) :
    StrictMonoOn (gammaCrit NT v c ωc S0 mc) (Ioi 0) ∧
      (∀ α α₂, αmin ≤ α → α ≤ α₂ → gammaCrit NT v c ωc S0 mc α₂ < γ →
        gammaCrit NT v c ωc S0 mc α < γ) ∧
      ((∃ α, αmin ≤ α ∧ gammaCrit NT v c ωc S0 mc α < γ) ↔
        gammaCrit NT v c ωc S0 mc αmin < γ) ∧
      (γ = 0 → ∀ α, αmin ≤ α → ¬ gammaCrit NT v c ωc S0 mc α < γ) := by
  sorry

/-- Biomass (i): enough surplus keeps the activity above `ω_c`. -/
theorem no_starvation_of_surplus {Mtot n B O N Bmax Omax m Km ωc : ℝ} (hm : m = Mtot - n - B - O)
    (hn : n ≤ N) (hB : B ≤ Bmax) (hO : O ≤ Omax) (hKm : 0 < Km) (hc0 : 0 ≤ ωc) (hc1 : ωc < 1)
    (hsur : ωc * Km / (1 - ωc) ≤ Mtot - N - Bmax - Omax) : ωc ≤ activity Km m := by
  sorry

/-- Biomass (ii): division beside a template of length `k` needs `M_tot ≥ N + k`. -/
theorem division_needs_template_surplus {Mtot N k B O m : ℕ} (hcons : N + B + O + m = Mtot)
    (hB : k ≤ B) : N + k ≤ Mtot := by
  sorry

/-- Biomass (iii): without recycling at most `M_tot` aborts occur. -/
theorem finite_aborts {n Mtot : ℕ} (len : ℕ → ℕ) (hlen : ∀ i ∈ Finset.range n, 1 ≤ len i)
    (htot : ∑ i ∈ Finset.range n, len i ≤ Mtot) : n ≤ Mtot := by
  sorry

/-- Concentration: a birth–death stationary law with nonincreasing birth rates is log-concave. -/
theorem stationary_logConcave {μ lam : ℕ → ℝ} {γ : ℝ} (hγ : 0 < γ) (hμ : ∀ n, 0 ≤ μ n)
    (hlam : Antitone lam) (hlam0 : ∀ n, 0 ≤ lam n)
    (hbal : ∀ n, μ (n + 1) = μ n * lam n / (γ * (n + 1))) (n : ℕ) :
    μ n * μ (n + 2) ≤ μ (n + 1) ^ 2 := by
  sorry

/-- The stock-limited birth rate is nonnegative and nonincreasing. Births are
suppressed at the last feasible count, including when the stock is not a multiple of `l0`. -/
theorem oligomer_rate_antitone {Ω ct s0 l0 Km : ℝ} (hΩ : 0 < Ω) (hct : 0 ≤ ct) (hs0 : 0 ≤ s0)
    (hl0 : 0 < l0) (hKm : 0 < Km) :
    (∀ n, 0 ≤ oligomerBirth Ω ct s0 l0 Km n) ∧ Antitone (oligomerBirth Ω ct s0 l0 Km) := by
  sorry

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
  sorry

/-- For an equilibrium oligomer density u below the washout cutoff c, bound the
stationary mass at and above c for every volume. The free-stock cutoff is s − l c. -/
theorem oligomer_washout_tail {Ω ct s l κ γ u c : ℝ} (hΩ : 0 < Ω) (hct : 0 ≤ ct)
    (hl : 0 < l) (hκ : 0 < κ) (hγ : 0 < γ) (hu : 0 < u) (hfree : 0 ≤ s - l * u)
    (heq : ct * activity κ (s - l * u) = l * (γ * u)) (hc : u < c)
    (μ : ℕ → ℝ) (hμ : ∀ n, 0 ≤ μ n)
    (hnorm : ∑ n ∈ Finset.range (⌊Ω * s / l⌋₊ + 1), μ n = 1)
    (hbal : ∀ n, μ n * oligomerBirth Ω ct s l (Ω * κ) n = μ (n + 1) * (γ * (n + 1))) :
    let h := (u + c) / 2
    (∑ n ∈ (Finset.range (⌊Ω * s / l⌋₊ + 1)).filter (fun n : ℕ => Ω * c ≤ (n : ℝ)), μ n)
      ≤ (u / h) ^ ⌊Ω * (c - h)⌋₊ := by
  sorry

/-- For an equilibrium oligomer density u above the cutoff c, bound the stationary
mass at and below c, the escape side of the free-stock threshold s − l c. -/
theorem oligomer_escape_tail {Ω ct s l κ γ u c : ℝ} (hΩ : 0 < Ω) (hct : 0 ≤ ct)
    (hl : 0 < l) (hκ : 0 < κ) (hγ : 0 < γ) (hu : 0 < u) (hfree : 0 ≤ s - l * u)
    (heq : ct * activity κ (s - l * u) = l * (γ * u)) (hc0 : 0 ≤ c) (hc : c < u)
    (μ : ℕ → ℝ) (hμ : ∀ n, 0 ≤ μ n)
    (hnorm : ∑ n ∈ Finset.range (⌊Ω * s / l⌋₊ + 1), μ n = 1)
    (hbal : ∀ n, μ n * oligomerBirth Ω ct s l (Ω * κ) n = μ (n + 1) * (γ * (n + 1))) :
    let h := (u + c) / 2
    (∑ n ∈ (Finset.range (⌊Ω * s / l⌋₊ + 1)).filter (fun n : ℕ => (n : ℝ) ≤ Ω * c), μ n)
      ≤ (h / u) ^ ⌊Ω * (h - c)⌋₊ := by
  sorry

end GeneticTakeover
