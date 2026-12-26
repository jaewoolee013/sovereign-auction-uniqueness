# Uniqueness and multiplicity in pay-as-bid sovereign debt auctions

**Jaewoo Lee · Lean 4 research note · 26 December 2026**

A low level of risk aversion alone need not deliver a unique auction outcome. In a finite model with at least three debt choices, the distribution of the shocks governing issuance matters. The motivating question comes from [Alves Monteiro and Fourakis, February 2025, §4.2](https://sfourakis.github.io/Discriminatory_Price_Auctions_and_Self_Fulfilling_Crises.pdf#page=14). The distinction between the broad question and the paper's additional probability-ratio hypothesis is essential.

## The order of the quantifiers

Fix the number of debt levels. The additive shocks are independent draws from one atomless distribution with full support on the real line. In the fixed-continuation model, assume positive consumption throughout the price box. For every admissible economy, ask whether there is some positive bound on relative risk aversion below which the equilibrium price and choice probabilities are unique. The bound can depend on that economy and the interval includes zero.

Under the hypotheses in [OR02Static.lean](OR02Static.lean), this universal property holds exactly for a location and positive scale family of Gumbel laws. These laws yield logit choice. When the property fails there is a counterexample economy. Other economies with the same shock law can still have unique outcomes.

## What changes when the government decides whether to repay?

[OR02TwoPeriod.lean](OR02TwoPeriod.lean) specifies terminal income and consumption after default. The government's optimal repayment choice determines the payoff to lenders. [OR02Classification.lean](OR02Classification.lean) gives the corresponding characterization for regular two-period economies. Its uniqueness statement compares equilibrium outcomes. The Gumbel existence result is separate. The construction in the restricted class uses a government discount factor strictly below the lender discount factor.

For any nondegenerate Gaussian shock law and any number of levels from three on, [Witness.lean](Witness.lean) supplies an economy with three distinct prices at a common positive traded quantity. Each relevant outcome has positive probability. The example works throughout a small interval of risk aversion. Its conclusion is stronger than a difference in quotes on unused bids. [Typed.lean](Typed.lean) treats a second family of shocks.

## Dynamic scope

[OR02GridThm.lean](OR02GridThm.lean) constructs multiplicity on each strictly increasing finite debt grid starting at zero with at least two levels. The economy can change with the grid. Here the default decision precedes observation of the issuance shock. This result leaves open the general infinite-horizon question under alternative information timing and the behavior of one fixed economy along a sequence of grids.

Start with [OR01Defs.lean](OR01Defs.lean) and [OR02Book.lean](OR02Book.lean) for the definitions. [OR02.lean](OR02.lean) lists formal results and [ProofCheck.lean](ProofCheck.lean) selects six checks. This edition focuses on the formal results and omits numerical experiments.


## Reproduction

This source snapshot contains a short account and the Lean formalization. Use a clean copy with Git and elan, the Lean toolchain specified in `lean-toolchain` and the Mathlib revision pinned in `lake-manifest.json`. The first run needs network access and sufficient memory and disk for Mathlib. From this directory, run each step in order and stop on error.

```sh
shasum -a 256 -c SHA256SUMS.txt
lean --version
lake exe cache get
LEAN_NUM_THREADS=2 lake build OR01 OR02
lake env lean ProofCheck.lean
```

Linux users can replace `shasum -a 256` with `sha256sum`. The cache step is optional. The last command prints the axioms of selected results. Check each line against the allowed set `propext`, `Classical.choice`, `Quot.sound`. The individual theorem statements and definitions specify the scope of the formal results. A build cannot establish the match to a reference paper, empirical validity or originality.

## Provenance

Claude developed the underlying formal proofs. GPT checked the results, added the two price-witness modules and prepared this source note. The snapshot contains research materials released for inspection. It makes no claim of peer review, journal acceptance or priority.
