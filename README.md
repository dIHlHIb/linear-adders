# All carries in linear size at optimal depth up to a constant

[Brenner and Silvanus, pp. 3 and 42](https://arxiv.org/pdf/2405.12765v2#page=42) ask for an all-carry circuit matching the depth lower bound up to an additive constant at linear size. Their linear-size construction has an extra log log log n term, and their construction at the optimal depth order uses O(n log n) gates. The published version is Theoretical Computer Science 1084 (2026), article 116167, [doi 10.1016/j.tcs.2026.116167](https://doi.org/10.1016/j.tcs.2026.116167). Page numbers here follow arXiv version 2. Further prior work is in Section 1 of the paper.

The [paper](paper.pdf) answers this asymptotic question affirmatively. For every n ≥ 2 it constructs **all n carries in O(n) gates and depth at most log₂ n + log₂ log₂ n + O(1)**. For n = 1 the only output is g₀. Inputs are arbitrary independent propagate and generate bits, available at time zero, and p_i = g_i = 1 is allowed. Gates are two-input AND and OR. Fan-out is unrestricted. The construction makes two cheap aggregates per odd chunk of the raw carry path and shares summaries across intervals.

## Limits

- Only the asymptotic question is answered. The constants are loose. No practical speed or area advantage is claimed.
- Fan-out is unbounded and grows with n.
- The theorem covers carries only. Forming p and g from two addends and the final sum bits needs a separate XOR wrapper (3n − 1 more gates and at most two more levels if XOR is one gate), which is not part of the monotone circuit or of these programs.

## Reproduce

In this directory with Python 3.10 or later, assertions on, no network or dependencies, run

```sh
python3 -B check.py
```

- [netlist.py](netlist.py) implements the generator. Use `net = Net(n)` and `outputs = net.adder()`. Wires 2i and 2i+1 are p_i and g_i. Entry j of `net.gates` produces wire 2n+j. Its triple gives the operation (0 AND, 1 OR) and two earlier wires. Output order is c₁ through cₙ. The list is an intermediate graph and its count includes unused gates. To get a circuit whose only sinks are outputs, delete every gate with no path to an output. This leaves 1,299 of 1,574 gates at n = 128.
- [truth.py](truth.py) exhausts 87,380 input vectors for each of three test settings and 750 path cases. [boundaries.py](boundaries.py) checks all monotone boundary assignments at five widths. At default n=128 it checks 16,512 probes and reports 1,574 gates at depth 21.
- [capacity.py](capacity.py) checks base charges, 257,224 rounding cases and 1,020 bit lengths. [independent.py](independent.py) tests maps, odd cuts and integer budgets separately from the generator. Some tests change parameters to force recursion. Only the default parameters are covered by the theorem. The final line is `PASS`.

The [article source](paper.tex) builds with pdfLaTeX and the AMS packages.

### Authorship and review

GitHub user **dIHlHIb**. The proofs, programs and text were produced with heavy use of AI systems. Independent AI reviews re-derived the proofs. No human expert or journal has reviewed this work.

The original text is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The code, tests and original machine-readable data are licensed under MIT. See [LICENSE](LICENSE) and [CITATION.cff](CITATION.cff).

## Lean 4.19.0

The main theorem of the paper is proved in Lean, with explicit constants and through a variant of the construction. For every n ≥ 2 one two-input AND/OR circuit computes all n carries with at most 3160n gates and depth at most d + ⌊log₂ d⌋ + 25, where d = ⌊log₂ n⌋. The one-bit case uses zero gates. The variant uses whole blocks and both incoming carry values in place of the odd chunks of the paper. Not covered by Lean are the exact construction of the paper, the lower bounds from prior work, and the Python generator with its reported measurements.

Run `sh check.sh` from this directory with the pinned toolchain. See [STATUS.md](STATUS.md) for the theorem names, assumptions and limits.
