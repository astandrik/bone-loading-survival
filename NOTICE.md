# Authorship, AI use and rights

Anton Standrik posed the research question and directed the study. He personally checked the proofs, results, code and figures and takes responsibility for the work.

OpenAI GPT-6 in Codex contributed substantially to the mathematical formulation, proof development, literature searches, analysis, interpretation and revision. It wrote and ran the programs, formalized selected results in Lean, drew the figures from computed data, and prepared the manuscript and release materials.

GPT-6.3 Astra in two separate OpenResearch conversations contributed mathematical ideas and checks. The first started from the published source and later checked the manuscript and calculations. Its contributions include the transformed trimming identity, the positive-margin criterion, strict-boundary examples and checks of timing and power claims. The second first read an earlier manuscript. That review and the local analysis independently obtained the two ordering passes and the single-split algorithm. The review also contributed the joint weak hazard order comparison, the negative-ratio certificate, a directional sensitivity check, a derivative example and counterexamples on monotonicity and unions of levels.

These AI checks do not constitute independent human peer review or replication in a second cohort. This retrospective study analyzes published mouse event ages. The pairings, possible dates and illustrative examples are mathematical constructions.

## License boundaries

The [MIT License](LICENSE) covers the original software, proof code, software documentation and original verification materials to the extent rights subsist. The manuscript text and figures in the typesetting inputs remain part of the preprint. The author retains copyright in the manuscript. The code license conveys no rights in the publisher's materials, third-party data, fonts or dependencies. See [Data and provenance](DATA.md) for the source and the changes made to the recorded ages.

## OpenResearch figure style

[code/orx_figstyle.py](code/orx_figstyle.py) is an unmodified copy of the [alphaXiv OpenResearch figure utility](https://github.com/alphaXiv/OpenResearch/blob/67fde0c6ce5432fe41e6c44a3d8cf1a64064b5a6/agent-skills/orx-figures/assets/orx_figstyle.py) from v0.2.32. The original license follows.

```text
MIT License

Copyright (c) 2026 alphaXiv

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```
