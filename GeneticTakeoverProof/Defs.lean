module

public import Mathlib

/-!
# Definitions

The definitions of `Challenge.lean`, character for character.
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

end GeneticTakeover
