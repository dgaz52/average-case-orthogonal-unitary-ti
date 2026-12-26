# Average-case orthogonal and unitary tensor isomorphism

Given a uniformly random tensor A over a finite field, how often can we efficiently decide whether A is equivalent to **any** second tensor B? The choice of B can depend on A.

The [theorem](TI/Final.lean) proves that a deterministic polynomial-time recognizer selects an invariant class of sources. A single fair-coin machine decides equivalence with zero error on accepted sources and abstains on rejected sources. Its expected running time is polynomial on every valid pair. This expectation is over the machine's coins. Only the coverage guarantees average over A.

## Formats and coverage

For positive dimensions a, b, c, store A as a matrix with c rows and ab columns. Three independent changes of coordinates act by sending A to R A (P ⊗ Q)ᵀ.

* Over a field of order q each factor preserves the standard dot product, so PᵀP = I. This includes the bilinear dot product in characteristic two.
* Over a field of order q² each factor preserves the standard Hermitian form, so (P⁽ᑫ⁾)ᵀP = I, where conjugation raises each entry to the q-th power.

Write m for the median of the three dimensions. The algorithms and positive constants c₀, C and B₀ are uniform over the fields, their presentations and the dimensions.

| Format | Coverage |
|---|---|
| All positive dimensions | Acceptance probability at least c₀/q |
| All dimensions at least two | Rejection probability at most min(1, C(1 + log m)/√m) |
| m < B₀ | Every source accepted |

For instance, for 2 × n × n tensors the upper bound on rejection tends to zero uniformly in the field. The second row does not apply to 1 × n × n tensors.

## How the proof fits together

The recognizer depends on the first tensor alone. Invariance makes its accepted set a union of orbits. Separate counting arguments bound the fraction of accepted sources. The decision procedure dispatches to two comparison programs covering large and boundary formats. Their correctness and cost bounds feed into a single machine that works for all field presentations and dimensions.

The last two proof modules assemble the [large-format computation](TI/M1640.lean) and the [boundary program](TI/M1666.lean). The final theorem combines these with the recognizer and density estimates. It proves existence of a decision procedure. It gives no guarantee of producing the three isometries.

## Checking the statement

The [Challenge](Challenge.lean) defines the field presentation, bit encodings, equivalence relation and machine semantics. `FormatConclusion` collects the guarantees, including the expected step bound T₀((abc + 1)(bitlength(q) + 1))ᵏ. `AllFormatRoot` fixes the order of quantification. The Challenge leaves one proof open for comparison. [Solution](Solution.lean) imports the independent [proof](TI/Final.lean).

With Lean 4.36.0 and the committed Lake manifest, run these commands from the repository root.

```sh
lake exe cache get
lake build
```

[Comparator](comparator.json) selects `Mathproof.Problem18RootClosure20261004.allFormatRoot` and allows only `propext`, `Classical.choice` and `Quot.sound`.

On Linux with Bubblewrap and unprivileged user namespaces available, run `bash scripts/verify-comparator.sh` for the kernel checks. The manual [GitHub workflow](.github/workflows/verify.yml) runs the same script. These verification files follow the [Palomar template](https://github.com/PalomarRegistry/PalomarTemplate).

## Provenance

The motivating question is Problem 1.8 of [Li, Li, Qiao, Tao and Wang, version 1](https://arxiv.org/pdf/2604.00591v1#page=12). The specification comes from *Exact Algorithms for Orthogonal and Unitary Tensor Equivalence over Finite Fields* (2 October 2026), §1.3, equation (1.3), and §9. That manuscript predates the machine proof. This repository ports the October proof from Lean 4.33 to Lean 4.36. The stronger deterministic and density guarantees in the [December paper](https://hexagonmath.org/2612.03146v1) are outside this declaration.

See [formalization.yaml](formalization.yaml) for sources and assistance, [LICENSE](LICENSE) for Apache-2.0 and [NOTICE](NOTICE) for third-party credits and modifications.
