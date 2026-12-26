# Can survivor selection explain late-life gains in mice assigned to bone loading?

**Analysis software and Lean proofs · v1.0.0 · 26 December 2026**

[Preprint on alphaXiv](https://www.alphaxiv.org/abs/2612.bone-loading-survival) · [Article DOI](https://doi.org/10.83249/rk7c-1566) · [Software DOI](https://doi.org/10.5281/zenodo.25651610)

[Reproduce the analysis](REPRODUCE.md) · [Evidence map](EVIDENCE.md) · [Proof scope](FORMAL-SCOPE.md) · [Data](DATA.md) · [AI use and licenses](NOTICE.md)

The central question is whether a gain in late days can be explained solely by differences in entry into a time window. This is a reanalysis of [Zhang et al. in Cell Metabolism](https://doi.org/10.1016/j.cmet.2026.09.020), with 60 mice per arm in each sex. It uses no new animals and no new biological measurements. A pairing is an allocation of mass between the two empirical laws. It is not an observed relationship between mice.

## Where to start

1. See Sections 1–3 for the endpoint audit and the fixed 730–900 calculation. On the female table the gap is 2,126 days over 60 slots. Every pairing contributes at least 1,316 of those days through two entrants. The male totals are 1,614 and 305.
2. Sections 4–5 move both ends to keep 170 days. Each pair may have a shared start in 720–744. The least fraction departing from 730 permitting failure of a female majority is 173/840. The male positivity threshold is 17/60. They refer to different assertions. [Three explicit plans](results/reference_plans.csv) and Appendix C.4 give a solver-free certificate.
3. Section 7 distinguishes resampling stability from uniform size control. At the empirical female alternative the power of an age-only level-5% test to establish majority at 730–900 is at most 18.74%. Requiring that majority to withstand 20% timing exceptions with duration fixed at 170 reduces the upper bound to 5.51%. Both are hypothetical, independent-sampling calculations.
4. Section 4.1 gives sharp information cutoffs for DTAL ages. If controls are fixed, retaining exact DTAL ages below days 902 and 890, respectively, and counts at or above those ages preserves the lower joint-day bound for females and males. Retaining the full signed-margin profile takes longer. These are deterministic facts about these empirical tables, not follow-up guidance.
5. The main text occupies pages 1–20. Theorem 9 (pp. 31–34) gives a two-pass quantile improvement on arbitrary laws. Theorem 10 and the weaker sufficient condition (pp. 36–42) give a sorted split and a second proof via prices. All 240 ages appear on p. 50. Priority for the full statements remains open.

## Interpretation and credit

The study and landmark comparisons were selected retrospectively, after the public result and initial comparisons were known. Differences between the arm distributions need not identify when an effect arose. There is no new experiment, evidence of a recovery mechanism or recommendation for human treatment.

Anton Standrik posed and directed the research, checked the proofs, results, code and figures, and takes responsibility for the work. OpenAI GPT-6 in Codex contributed to the mathematics, analysis, software, Lean proofs, plots and writing. GPT-6.3 Astra in two separate OpenResearch conversations contributed mathematical arguments and checks. [Full disclosure](NOTICE.md) and Appendix E.2 describe the division of work. The preprint has not received independent human peer review.

Cite the article for the scientific claims and the versioned software for these computations. The [MIT License](LICENSE) applies to the original software and proof code. The [source data](DATA.md), article and third-party components retain their respective terms.
