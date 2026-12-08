# Copy Fidelity Caps Genetic Takeover When a Template's Errors Can Replace It

This is the Lean 4 package that accompanies the paper of the same title, Paper II of a series on the origin of genetic heredity. The paper's LaTeX source and PDF are in [`paper/`](paper). Paper I is *From Chemical Heredity to Genetic Templates* ([Hexagon 2612.00580v1](https://hexagonmath.org/2612.00580v1); Lean formalization: [Palomar 2026-12-06-000017, version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-06-000017&version=1)).

A template lineage competes with compositional (non-template) heredity. Its master copy is *unprotected*: an erroneous copy can replace the master that made it. The paper follows the consequences from a reactor of two positions to a large reactor and onto a finite, shared stock of monomer. Every statement is in `Challenge.lean` and is proved in `Solution.lean`.

## What is proved here, and what is not

**Proved in Lean.** Every formula-level result of the paper, about explicitly defined objects:

- the long-template series `S(x, y)` with its tie rule, its closed form at integer throughput, its value as an average of block sums at every rational throughput, and its one-sided limits there;
- the fidelity floor `Ξ ≤ q`, `Ψ_* ≤ q` for every finite compositional chain, stated through the chain's first-step inequalities over an arbitrary substochastic kernel, and for the long-template laws; its sharpness; the neutral-mutant critical fidelity `(19 - √241)/6`;
- monotonicity of the laws, and the exact throughput windows in which removing protection helps, at mutant slowdowns `σ = 3/2`, `2`, every `σ ≥ 3` and `σ = ∞`, with no window at `σ = 1`;
- the rate comparisons of junk takeover, the seeding equations and the error threshold at template length `k`;
- the abortion rate equation `Φ(β, x) = t` (unique positive root, monotonicity of the master and junk rates, full abortion restores protection);
- the finite-`K` ceiling `C_K(q)` as the value of the comparison chain's Dirichlet problem, the comparison bound assuming domination only at the interior master counts `0 < n < K`, the same ceiling for the supremum of finite-horizon hitting probabilities from one master, `C_2 = q`, the power bound and the limits `1`, `1/2`, `0`;
- the quasispecies share, the paired-copy rates, the monomer-activity clock, the sequestration flux `J_seq`, washout and the abortion–sequestration window, and the biomass bounds. For the reduced oligomer process with other masses fixed, Lean constructs a normalized stationary law and proves detailed balance and log-concavity. Births stop at `N = ⌊Ω s₀/l₀⌋` and recycling removes one oligomer at rate `γ n` in state `n`. At a fixed cutoff `c` distinct from the positive equilibrium oligomer density `u`, set `h = (u+c)/2` and `d = ⌊Ω |u−c|/2⌋`. The stationary probability of washout (`n ≥ Ωc` when `u < c`) is at most `(u/h)^d`. The probability of escape (`n ≤ Ωc` when `0 ≤ c < u`) is at most `(h/u)^d`. Both bounds include equality at the threshold.

The critical fidelities are defined as infima, `q_u = inf {q ∈ [0, 1] : Ψ_* > 1/2}`, so the window theorems compare well-defined real numbers. For example:

```lean
theorem GeneticTakeover.window_sigma_two :
    (∀ ν, 1 < ν → ν ≤ 4 / 3 → qU ν 2 < qP ν) ∧ (∀ ν, 4 / 3 < ν → qP ν < qU ν 2)
```

**Conventional arguments in the paper.** The following connections to the full stochastic and fluid models are outside the Lean proofs:

- the exact decomposition of the two-position race (Proposition 1) and its long-template limit;
- the time change and renewal limits of the reactor (Theorem 5) and the branching approximation behind the seeding equations;
- the comparison of the reactor's master count, which is not a birth–death chain, with the comparison chain (Theorem 8);
- the finite-`k` share formula, the time change of Theorem 11(i), the renewal-reward theorem, the mean-field limits, and the sharper integral expression for the large-volume decay rate;
- all numerical evidence.

The paper carries a *formal status* note after every result, and its Appendix H maps each statement to its Lean declarations. `formalization.yaml` records the same boundary statement by statement.

## Paper ↔ Lean

| Paper | Lean theorems (namespace `GeneticTakeover`) | Module |
|---|---|---|
| Theorem 2 | `S_nat`, `S_rat`, `tendsto_S_left`, `tendsto_S_right` | Floor, Laws, Block |
| Theorem 3, Lemma B.1 | `race_le_fidelity_chain`, `master_le_fidelity_chain`, `floor_laws`, `half_le_qU`, `tendsto_psiU_fidelity`, `race_neutral`, `neutral_critical_limit`, `tendsto_psiP_one`, `protected_beats_floor` | Floor, Main |
| Theorem 4(i) | `S_mono_x`, `S_mono_y`, `psiU_mono_q`, `psiU_mono_nu`, `psiU_mono_sigma`, `psiP_mono_q`, `psiP_mono_nu` | Laws |
| Theorem 4(ii)–(iv), Lemma B.2, Table 5 | `window_sigma_three_halves`, `window_sigma_two`, `window_sigma_ge_three`, `window_inert`, `no_window_neutral`, `window_witness` | Window |
| Theorem 6, error threshold | `junk_top_iff`, `seeding`, `junk_beats_master_of_neutral`, `compartments_clear`, `qcat_one`, `qcat_ge_long`, `tendsto_qcat` | Reactor |
| Theorem 7 | `Phi_existsUnique`, `xM_lt_of_lt`, `xU_lt_of_lt`, `abortion_full`, `junk_wins_neutral`, `master_beats_junk_full`, `master_beats_junk_upward`, `alpha_eff_ge` | Abortion |
| Theorem 8 | `dirichlet_exists`, `dirichlet_value`, `dominated_le_ceiling`, `fixation_sup_le_ceiling`, `ceiling_two`, `ceiling_le_pow`, `tendsto_ceiling` | Main, Ceiling |
| Theorem 9 | `tendsto_share`, `share_of_ratio`, `rateU_lt_rateM_iff`, `share_bounds` | Reactor |
| Theorem 10 | `duplex_euler_lotka`, `duplex_symmetric`, `duplex_mismatch_only`, `duplex_all_mismatches` | Reactor |
| Theorem 11 | `uniform_jump_invariant`, `ray_growth_exact`, `benchmark_threshold`, `fixed_volume_equilibrium`, `throughput_amplification` | Stock |
| Theorem 12 | `Jseq_renewal`, `Jseq_pos`, `Jseq_lt`, `Jseq_strictMonoOn`, `washout` | Stock |
| Theorem 13 | `abortion_window` | Stock |
| Proposition 14 | `no_starvation_of_surplus`, `division_needs_template_surplus`, `finite_aborts` | Stock |
| Proposition 15 | `stationary_logConcave`, `oligomer_rate_antitone`, `oligomer_stationary_law`, `oligomer_washout_tail`, `oligomer_escape_tail` | Stock, Concentration |

The definitions are in `GeneticTakeoverProof/Defs.lean` and, character for character, in `Challenge.lean`. The proofs are in the namespace `GeneticTakeoverProof`, in the modules `GeneticTakeoverProof/Laws`, `Window`, `Floor`, `Block`, `Reactor`, `Ceiling`, `Abortion`, `Stock`, `Concentration` and `Main`. In the paper's notation, `race` is `Ξ^∞`, `psiU` is `Ψ_*^∞`, `psiUInert` is `Ψ_*^∞` at `σ = ∞`, `psiP` is `Ψ_prot^∞`, and `Sm`, `Sp`, `St` are `S(x^-, ·)`, `S(x^+, ·)`, `S(x, ·)` at `x = p/d`.

## Build and check

Use the Lean release selected by `lean-toolchain` and the Mathlib revision pinned in `lake-manifest.json`.

```sh
lake exe cache get
lake build
lake build Challenge
```

`lake build` compiles the proof library and `Solution.lean` with warnings treated as errors. `lake build Challenge` compiles the statement file, which emits one deliberate `sorry` warning per theorem. `comparator.json` lists the 75 theorems and the permitted axioms `propext`, `Classical.choice`, `Quot.sound` for the [comparator](https://github.com/leanprover/comparator).

No file other than `Challenge.lean` contains `sorry`, and no file uses `native_decide` or declares an axiom.

## License

Apache-2.0. See [LICENSE](LICENSE).
