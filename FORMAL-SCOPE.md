# What the machine checks cover

This map links mathematical claims to specific source ranges, declarations and type checks. The hashes bind this release to the PDF and the Lean files. Matching a type to a manuscript statement requires separate mathematical judgment. The second OpenResearch review covered the manuscripts. Kernel replay concerns only the formal declarations described here.

[Preprint](https://www.alphaxiv.org/abs/2612.bone-loading-survival) · [Bound source files and hashes](verification/statement_map.json) · [Complete evidence index](EVIDENCE.md)

## Theorem 9

The paper's [statement](ordering.tex) on p. 31 concerns arbitrary Borel laws, including atoms, all common starts, and monotone integrable real scores. Its construction uses opposite ranks on the strictly positive part, followed by equal ranks on the enlarged nonpositive part. The measure argument, the strictness characterization and the connection to joint weak hazard ordering are ordinary mathematical proofs.

The fully finite existence assertion on p. 33 has a different proof by descent. [Ordering.lean](formal/Ordering.lean), lines 156–161, states this consequence as `Ordering.simultaneous`. It is independent of the two-pass program. A pair contains two natural ranks. The descent sum uses the identity score over a fixed list of all original cuts. At each exchange the potential strictly decreases. It is bounded below by zero. There is no admission of a termination oracle as a hypothesis.

| Position | Binder or requirement | Classification | Meaning and location |
|---|---|---|---|
| 1 | Input list r | SOURCE | Finite pairs, pp. 31 and 33, arbitrary order and ties |
| 2 | Output list s | Witness | One existential choice before every score and cutoff |
| 3 | Two list permutations | Conclusion | Preserve the control and treated multisets separately |
| 4 | Pair p in s | TYPING | First member considered in the order test, line 24 |
| 5 | Pair q in s | TYPING | Second member in the same list |
| 6 | Absence of conflict | Conclusion | For x strictly increasing, the positive subsequence has weakly decreasing y, and the nonpositive one weakly increasing y |
| 7 | Cut a | SOURCE | Any natural rank cutoff, strict entry, line 27 |
| 8 | Score g | SOURCE | Integer-valued function on the ranks |
| 9 | Index i | TYPING | Input of the monotonicity condition |
| 10 | Index j | TYPING | Second input of the monotonicity condition |
| 11 | i ≤ j implies g(i) ≤ g(j) | SOURCE | Monotonicity is the only restriction on scores |
| 12 | Sum inequality | Conclusion | Unnormalized common-window contribution is weakly smaller |

For the finite specialization, there are four SOURCE inputs and four TYPING binders in this expansion. There are no STANDING, RULED or EXCESS assumptions. The existential and the goals are displayed separately. [CheckOrdering.lean](formal/CheckOrdering.lean) imports the statement with the order predicate expanded. Equal first coordinates can be reordered within a tie without changing the scored sums. To recover real observations in a finite table, encode the distinct ages by increasing ranks starting at 1, with cutoff rank 0 available. Nonnegative linear combinations of upper step scores then recover all monotone scores on the finite support. This last transfer and the law-level extension are not Lean conclusions.

## Theorem 10

[The general result](split.tex), pp. 36–40, contains several different assertions. The files below cover separate links in the proof. They do not form a single formal proof of the general real-valued theorem.

| Export | Inputs and actual conclusion | Limit |
|---|---|---|
| [Split.singleSplit](formal/Split.lean), line 165 | For a natural height bound H and a list of levels and tagged items with item values at most H, there exists a list preserving both projections. Its ordered linear reward dominates the initial actual reward and does not exceed its own actual reward. | A residual assignment, after the early blocks have been removed |
| Split.blocks, line 180 | Given the upper bound and the established absence of inversions, any two selected rows satisfy the ordered-block implications. | Equal levels can be permuted. It does not assert a unique optimum. |
| Split.increment, line 221 | For any finite list of unit-layer count pairs, any integer fee sequence and any index, the first difference of the objective equals the excess-layer count less that fee. | Integer layers with multiplicity |
| Split.optimalCount, line 257 | For such counts and a nondecreasing fee sequence, among the first R fees the number of strictly positive increments is a maximizer. Its value is the initial value plus the sum of positive increments. | A sorted finite fee list can be prolonged by its last value, or by zero when empty. |
| [Duration.jointPrice and Duration.singlePrice](formal/Duration.lean), lines 86 and 106 | The two signed inequalities hold on each permitted pair in each discrete model, with the price set taken to be a prefix of levels. | The special prefix suffices for the six data examples. It is not substituted for the general set G in the proof of the weaker reserve. |
| Duration.sumPrices, line 134 | Sums of the two bounds over an arbitrary valid finite list. | Does not require optimality of the input list |
| Duration.boundFWhole through Duration.boundMEnds, lines 194–299 | Each of six concrete plans contains 60 rows, is feasible, evaluates to the two claimed totals and gives those extrema against every competitor with the same projected margins. | Finite empirical instances only |

The typed inputs of the split argument are the row list, the bound on column values, the two column types and integer levels. The binary activation is an output variable in the ordered improvement. No active count, sorted optimizer, solving program or late-supply assertion is supplied as a premise to `singleSplit`. [CheckSplit.lean](formal/CheckSplit.lean) expands the order into the four block implications and verifies the numerical interpretation of a height and a fee. The connection between the extrema for a given active count and the sorted layer representation is the mathematical identity on p. 38. The application to real heights is in the text.

### Expanding the six numerical claims

Each export is a closed proposition with no free assumptions. It specializes `Duration.exactExample` with fixed mode, integers and a concrete list. The last clause quantifies over a competing list, then separately assumes equality of the two projected multisets by permutations and admissibility of every row. There are three SOURCE restrictions on competitors and one TYPING binder for the competing list. There are no STANDING, RULED or EXCESS assumptions in this finite comparison. The article permits arbitrary pairings of the two recorded marginals, with a start shared within a pair. It does not assume a real matching of animals.

| Mode | Admissible starts on the relative scale | Lower sum of joint days, female / male | Upper sum of single days, female / male |
|---|---|---:|---:|
| Whole | Every integer 0–24 | 618 / −169 | 1007 / 1473 |
| Endpoints | 0 or 24 | 631 / −169 | 1007 / 1473 |
| Knot closure | Integer starts plus the left limit at each positive integer | 617 / −169 | 1007 / 1473 |

The coordinate formulas use a 170-day duration, ages after 720 clipped to 0–194, and entry strictly after the chosen start. At a left limit only, the entry test allows equality. [CheckDuration.lean](formal/CheckDuration.lean) expands all three admissibility predicates and the joint score. [projections.py](verification/projections.py) compares every marginal in the six plan lists to the source frequencies, recomputes the totals, and rejects a changed Lean coordinate and a changed printed age. No input parser runs inside the kernel.

For integer event ages, the exact real-shift infimum reduces to the finite closure because the cost is affine between successive knots. The female closure includes an unattained limit at the event age 722. Fractional couplings reduce to permutations at fixed edge infima by the finite assignment theorem. The passages from the closure to real shifts and from permutations to general couplings are mathematical arguments outside the formal modules.

## Integrity boundary

The [replay program](verification/lean.py) builds each module in temporary storage, compiles its importing checks, inventories the declared axioms and requests fresh kernel replay. The accepted standard axioms are propositional extensionality, choice and quotient soundness. The [independent SMT files](verification/prices.smt2) test real inequalities at the 730 reference and [the signed male ratio](verification/negative_ratio.smt2). They are separate from kernel acceptance.

A change to a definition, input, witness or theorem must be judged on the corresponding mathematical statement. The source map and package manifest identify the files in this release. The mapping itself is an aid to inspection.
