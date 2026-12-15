# The last reversal with unary lengths

[Michael S. Moniz](https://orcid.org/0009-0002-7869-5183) · Solo Artificial Intelligence Laboratory (S.A.I.L.) · Preprint 1.0

[Read the paper](SAIL_Last_Reversal_v1_0.pdf) · [Zenodo record](https://doi.org/10.5281/zenodo.25220878) · [Browse the proofs](proofs/) · [Download the original proof ZIP](https://zenodo.org/records/25220878/files/SAIL_Last_Reversal_Proofs_v1_0.zip?download=1)

Given $k$ wall lengths, can two balanced preparations attain all $2k-3$ reversals of the lead? The paper proves that deciding whether the final reversal is attainable is **strongly NP-complete**. It also proves strong NP-completeness for a second ordering problem on doubled lists.

## Two ordering problems

In **strict interlacing**, choose two permutations of the same indexed list. Their proper running totals must alternate strictly. In **positive-prefix alternating ordering on doubled lists**, freely arrange two copies of the list. Starting at zero, subtract the previous residual from each entry. Every intermediate residual must be positive and the last must be zero.

Weaving two interlacing permutations gives a successful free order. The converse fails. Theorem 2 gives a 26-wall example where the free order succeeds and interlacing fails.

| Result | Paper | Lean starting point |
| --- | --- | --- |
| Strict interlacing with exactly two entries equal to 2 and all others above 4 | Theorem 1, pp. 1–4 | [ThreePartition.lean](proofs/ThreePartition.lean) |
| A list separating the two decisions | Theorem 2, p. 7 | [Separation.lean](proofs/Separation.lean) |
| Two rows of bounded signed steps | Theorem 3, p. 8 | [SignedRows.lean](proofs/SignedRows.lean) |
| Doubled lists with four entries equal to 2 and all others above 4 | Theorem 4, pp. 9–10 | [AuxReduction.lean](proofs/AuxReduction.lean) |

The paper credits [Zixuan He’s unrestricted ordering result](https://doi.org/10.5281/zenodo.25124372). Page 11 explains the distinction. The earlier reversal bound appears in [When the Stronger Pull Switches](https://doi.org/10.5281/zenodo.25111913).

## Reproduce the checks

Use Python 3.10 or later and Lean 4.19.0. Run the following from the repository root with Lean on your path.

```sh
cd proofs
python run_review.py --lean
```

For the Python checks alone, use `python run_review.py` in the same directory. The scripts use the Python standard library and the libraries bundled with Lean. See the [reproduction guide](proofs/README.md) and [reference transcript](proofs/Build.txt).

The full run rebuilds 32 Lean proof modules, inspects 106 selected axiom reports and compares Lean and Python outputs on 289 inputs. Lean checks the discrete reductions. The continuous argument, complexity analysis and external hardness result are written or cited. Pages 11–14 describe the scope, credit the AI contributions and document the review status. This is a preprint.

## Cite the archived version

Moniz, M. S. (2026). *The last reversal with unary lengths* (Version 1.0). Zenodo. [10.5281/zenodo.25220878](https://doi.org/10.5281/zenodo.25220878).

The PDF and [proof archive](SAIL_Last_Reversal_Proofs_v1_0.zip) reproduce the two deposited files. [SHA256SUMS](SHA256SUMS) identifies both. The [proofs directory](proofs/) contains the unmodified contents of that ZIP, including its [original manifest](proofs/SHA256SUMS.txt).

## Licenses and credit

The Lean and Python source code is available under the [Apache License 2.0](LICENSE). The paper, including the PDF and [manuscript text](proofs/Manuscript.md), is licensed under [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/). See [NOTICE](NOTICE) for the scope of each license and attribution.
