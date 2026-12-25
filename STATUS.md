# Lean coverage of the all-carry theorem

The main theorem (all carries, linear size, depth log₂ n + log₂ log₂ n + O(1)) is proved in Lean with explicit constants, through a variant of the construction in the paper. The exact odd-chunk construction, the lower bounds from prior work and the Python generator are not covered.

Names are in `Carry`. Logarithms in the Lean bounds are `Nat.log2`, rounded down.

| Claim | Status and Lean result |
|---|---|
| §1 all outputs, one monotone circuit | **PROVED** by `allCarries`. For every n ≥ 2, at most 3160n gates and depth at most d + ⌊log₂ d⌋ + 25 for d = ⌊log₂ n⌋. This implies the stated upper bound. `oneBit` proves the n = 1 case. |
| Model and semantics | **PROVED** by `build`, `genuine`, `rawCarry` and `Legal.trim`. The list is in reverse topological order. Each gate has two earlier sources, a kind and a common input deadline. Its output deadline is one later. All gates meet the global budget. Sources can be reused freely. |
| §2 summaries | **PROVED** for the variant by `bit`, `join`, `fourFactor`, `fourValue`, `summarize` and `prepare`. |
| §§3–4 weighted path | **PROVED** for the variant by `pack`, `cut`, `expand`, `weighted`, `Tree.realize` and `oneOutput`. |
| §5 shared boundaries and all inner carries | **PROVED** by `boundaries`, `localPrefixes`, `finishBlock` and `assemble`. The quantitative estimates are `absorb`, `fee`, `sizing` and `rounding`. |
| Exact odd-chunk algorithm, original parameter choices and Python checks | **NOT covered**. |
| §6 connectedness, pruning to output sinks, explicit physical inclusion of the unused p₀, lower bounds in prior work and §7 XOR wrapper | **NOT covered**. The existence statement permits unused gates. |

## Circuit interpretation

A `Signal` is a Boolean function of all input pairs. Neither input bit constrains the other. Although assignments extend to all natural indices, `Source` permits only indices below n or signals computed by a gate in the given list. `Legal` checks that condition in the preceding list for both inputs. Equality of signals is equality on the entire assignment space. Consequently a single fixed choice of witnesses suffices for all inputs. `Ready` additionally allows temporary constants. `emit` folds them, and `AllCarries` requires actual sources for outputs 1 through n. `Grow` bounds the number of added gates while preserving existing ones.

## Relation to the proof in the paper

Use b = false for OR and b = true for AND. For each transfer T keep T(false), T(true) and one factor per operation. For a single pair the factors are p for OR and g for AND. `Block.law` permits either operation at a cut. In particular the orientation and the incoming bit can differ. This removes the parity restriction on cut positions.

Take a = d+1, t = ⌊log₂ a⌋+1 and q = 2^t. There are 2^j blocks of q² pairs with j = max(0,a−2t). Pad high inputs with zero pairs. Four-way recursion gives factors by D = 2t and evaluations by D+t+2. Allow the latter until D+r with r = t+6. Set R = 2^(r+1). At relative deadline h the path budget is s + (R+8h)m ≤ 2^h with 8h ≤ R. Direct expansion handles m ≤ R/2. Otherwise the largest fitting high block count suffices, with the higher parent rate paying for rounding and extra factors.

Each boundary recursion computes both local carries and prefix propagates. A separate single-output tree provides the fast carry of the low half. The shared local prefixes use adjacent pairs and fill missing odd prefixes. Padding and all small sizes are included in the integer bounds.

Examples cover n = 2 and n = 128, as well as simultaneous true inputs. Negative checks decrease the two sharp constants in `absorb` by one and request a zero gate budget in `allCarries`.

## Verification

Core and Std only. No uses of `native_decide`. The check builds from fresh source copies, prints the dependencies of the main theorems and permits only `propext`, `Classical.choice` and `Quot.sound`. It also rejects three false variants of the statements. The optional `LEANQ` variable names a command wrapper and `QUIET_FILE` a pause flag. No C compilation is required.

Lean code under MIT, documentation under CC BY 4.0. These additions and README edits are by dIHlHIb. See [LICENSE](LICENSE).
