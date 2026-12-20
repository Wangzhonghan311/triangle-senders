# Positive signal senders for triangles in graphs without four-cliques

**[Preprint (PDF)](main.pdf)** · [LaTeX](main.tex) · [Verification output](verification.txt) · [File checksums](SHA256SUMS)

**Zhonghan Wang** · [Zenodo](https://doi.org/10.5281/zenodo.25440682) · [Lean 4 source](https://github.com/Wangzhonghan311/triangle-senders/tree/c0d1a04adcfa9bac0fb348975f199b0bf391b01f) · [Palomar record](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000300&version=1)

The formalization covers the 19-vertex lower bound and the six-copy construction.

On 20 December 2026 the author attribution was clarified. The mathematical results, proofs and verification code are unchanged. [Original release](https://github.com/Wangzhonghan311/triangle-senders/releases/tag/v1.1.0).

In every K4-free graph on at most 18 vertices, any pair of distinct edges can receive different colours in a red-blue edge colouring without monochromatic triangles. A positive signal sender therefore needs at least 19 vertices, even when the terminals share an endpoint.

## Reproduction

From the repository root, run

```sh
./verify_schemes.sh
```

Use a writable directory with a POSIX shell, mktemp, gzip, Python 3.8+ and a C++17 compiler with GCC or Clang builtins. The verifier checks 103,164 nine-vertex classes and 3,229,561 schemes, then tests a corrupted certificate. Expect exit code 0 and a final PASS. The paper handles the lifting and the seven exceptional graphs. The 101-vertex bound in Section 6 applies only to that construction.

## Contributors and terms

Zhonghan Wang directed the investigation and checked the proof of the 19-vertex lower bound, including the colouring argument and the seven exceptional graphs. He takes responsibility for the results. OpenAI Codex assisted with proof development, implementation and testing, and drafted the manuscript. This preprint has not been peer reviewed.

The manuscript and original accompanying data are released under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Source code is distributed under [Apache-2.0](LICENSE). Third-party materials retain their original licences.

Release v1.1.1, 20 December 2026. To typeset the manuscript, compile main.tex twice with pdfLaTeX or use Tectonic.
