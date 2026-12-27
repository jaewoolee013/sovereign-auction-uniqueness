# Uniqueness and multiplicity in pay-as-bid sovereign debt auctions

**Jaewoo Lee · Lean 4 research note · v0.2.0 · 27 December 2026**

In one economy the government issues the same distribution of debt in three equilibria, yet receives very different amounts of cash. In each auction a lender pays the price it bids. A lower-ranked bid is accepted only when the government borrows enough. Repayment risk conditional on that event determines the price of each unit.

[Mathematical note and proof](PROOF.md) · [Map from economic assumptions to Lean declarations](PROOF.md#9-from-assumptions-to-declarations) · [Reproduction](#reproduction)

## One economy across debt grids

The government can issue any face value from 0 to 10. The same random preference function, restricted to each finite grid, generates at least three stationary Markov equilibria on **every** grid with endpoints 0 and 10 and maximum gap at most 0.05. Three equilibria also exist on the full interval. The model has linear utility, two equally likely public states drawn independently each period, one-period bonds and permanent exclusion after default. The government decides whether to repay before it learns its issuance preference.

The table gives the continuous model's outcomes conditional on an auction opening today. The default probability refers to the next period.

| Equilibrium | Expected face value | Expected proceeds | Default probability |
|---|---:|---:|---:|
| H | 7.50 | 6.00 | 0% |
| L | 7.50 | 3.64 | 30% |
| T | 7.50 | ≈ 0.85476 | ≈ 68.88% |

All three bid schedules differ at every positive rank. H and L use strictly positive prices throughout. **T allows sales at zero** on a terminal interval. The three schedules are strictly positive on the first unit. The exact expressions are in [section 4](PROOF.md#4-three-continuous-outcomes).

- [OR03Three.lean](OR03Three.lean) proves existence and convergence for selected equilibria as the maximum gap vanishes. [OR03Receipts.lean](OR03Receipts.lean) controls the error in actual proceeds for T.
- [OR03Aligned.lean](OR03Aligned.lean) and [OR03Five.lean](OR03Five.lean) show how two branches can approach the same limit and give at least five distinct outcomes on one grid of 206 points. The results leave open the exact count on arbitrary grids.
- With a fresh uncentered independent Gumbel shock at every grid point, adding choices raises the expected value of repayment. Under a uniform bound on the loss from repaying, sufficiently large menus force strict repayment and determine values, issue probabilities and prices on active units. [OR03Main.lean](OR03Main.lean) applies this result to the same fundamentals with the changed shock specification. Cell-weighted shocks are a separate question.

## When does the government observe the shocks?

A second economy offers two quantities, zero and one positive debt level. Default can be chosen before or after observing two independent Gumbel shocks. For every positive inverse scale, the construction fixes a common debt level and a positive interval of relative risk aversion starting at zero. All other primitives stay fixed across the two timings.

| Default decision | Attainable transaction prices |
|---|---|
| Before the shocks, with a pure decision rule | Exactly 0.4 and 0.8 |
| After observing the shocks | At least one in each of (0.3, 0.5), (0.5, 0.7) and (0.7, 0.8) |

[OR03Observed.lean](OR03Observed.lean) gives actual trades, strict choices almost surely and issue probabilities conditional on repayment. [OR03Count.lean](OR03Count.lean) proves the upper bound for pure decisions before observation. The number of equilibria after observation may exceed three.

## Relation to the earlier results

[Alves Monteiro and Fourakis, February 2025, §4.2](https://sfourakis.github.io/Discriminatory_Price_Auctions_and_Self_Fulfilling_Crises.pdf#page=14) motivates the question with fixed continuation values. The dynamic examples here solve for continuation values separately in each equilibrium. They are compatible with conditional uniqueness. The paper's additional probability-ratio assumption matters when comparing the static results. The model conventions above specify the scope of the timing comparison.

This edition retains the Lean sources of v0.1.0. The earlier [finite-grid construction](OR02GridThm.lean) allowed the economy to change with the grid. [OR01Defs.lean](OR01Defs.lean) and [OR02Book.lean](OR02Book.lean) give the basic definitions.

For a fixed number of debt levels of at least three, take independent draws from a common atomless law with full support on the real line. Assume consumption is positive throughout the price box. With fixed continuation values, ask whether **every admissible economy** has a positive bound on relative risk aversion below which the equilibrium price and choice probabilities are unique. The bound may depend on the economy and the interval includes zero. [OR02Static.lean](OR02Static.lean) shows that this property holds exactly for Gumbel laws with a location and positive scale. Other shock laws can still give uniqueness in particular economies.

[OR02TwoPeriod.lean](OR02TwoPeriod.lean) lets optimal repayment determine lenders' payoffs. [OR02Classification.lean](OR02Classification.lean) characterizes uniqueness for regular two-period economies, with existence treated separately. The restricted construction uses a government discount factor below the lenders' discount factor. For every nondegenerate Gaussian shock law, [Witness.lean](Witness.lean) supplies three prices at a common positive traded quantity for a small interval of risk aversion. [Typed.lean](Typed.lean) treats another family of shocks.

## Reproduction

Start in a clean extraction of the source package or a clean checkout. Install Git and elan. Use Lean 4.37.0 as specified by [lean-toolchain](lean-toolchain) and the nine Git revisions in [lake-manifest.json](lake-manifest.json). The first run needs network access and sufficient disk space and memory for Mathlib. The cache step can be omitted if the pinned dependencies are already built. On Linux, use `sha256sum -c SHA256SUMS.txt` in place of the first command.

```sh
set -e
shasum -a 256 -c SHA256SUMS.txt
lean --version
export LEAN_NUM_THREADS=2
lake exe cache get
lake build OR01 OR02 OR03
lake env lean checks/All.lean
lake env lean checks/Print.lean
```

[All.lean](checks/All.lean) checks that all 135 project modules are loaded, rejects local axiom declarations and rejects dependencies on axioms outside `propext`, `Classical.choice` and `Quot.sound`. [Print.lean](checks/Print.lean) prints dependencies for 80 selected declarations, including the six earlier checks in [ProofCheck.lean](ProofCheck.lean). The counts include earlier results. The build uses the pinned Mathlib dependencies. Formal verification covers the Lean statements. Interpretation of the model and its correspondence to the motivating paper require separate judgment.

The optional diagnostics below use Python 3.9 or later with the standard library. Run with assertions enabled. Four scripts use exact rational checks on selected grids. The timing example is a floating-point diagnostic for the alternative debt level 24 divided by the inverse scale. The formal timing theorem uses 1 plus 1,000 times the expected sum of absolute shocks. The two parameter choices serve distinct purposes.

```sh
set -e
python3 checks/single_cutoff.py
python3 checks/two_cutoffs.py
python3 checks/grid_ties.py
python3 checks/five_outcomes.py
python3 checks/timing_example.py
```

## Provenance

Jaewoo Lee directed the project. Claude developed the underlying formal proofs in v0.1.0. GPT checked those results, added the two price-witness modules and prepared the earlier source note. GPT agents developed the fixed-economy and information-timing extensions, their Lean proofs, the numerical checks and the accompanying exposition. This is a research draft for inspection. It makes no claim of peer review, journal acceptance, empirical validation or priority.
