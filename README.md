# Positive signal senders for triangles in graphs without four-cliques

**[Preprint (PDF)](main.pdf)** · [LaTeX](main.tex) · [Verification output](verification.txt) · [File checksums](SHA256SUMS)

In every K4-free graph on at most 18 vertices, any pair of distinct edges can receive different colours in a red-blue edge colouring without monochromatic triangles. A positive signal sender therefore needs at least 19 vertices, even when the terminals share an endpoint.

## Reproduction

From the repository root, run

```sh
./verify_schemes.sh
```

Use a writable directory with a POSIX shell, mktemp, gzip, Python 3.8+ and a C++17 compiler with GCC or Clang builtins. The verifier checks 103,164 nine-vertex classes and 3,229,561 schemes, then tests a corrupted certificate. Expect exit code 0 and a final PASS. The paper handles the lifting and the seven exceptional graphs. The 101-vertex bound in Section 6 applies only to that construction.

## Contributors and terms

Project maintainer: Zhonghan Wang. AI systems assisted with proof development, implementation and testing. Codex drafted the manuscript. This preprint has not been peer reviewed.

The manuscript and original accompanying data are released under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Source code is distributed under [Apache-2.0](LICENSE). Third-party materials retain their original licences.

Release v1.1.0, 12 December 2026. To typeset the manuscript, compile main.tex twice with pdfLaTeX or use Tectonic.
