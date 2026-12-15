# The last reversal with unary lengths

Michael S. Moniz · Solo Artificial Intelligence Laboratory · Preprint 1.0 · 14 December 2026

## What to run

Extract the archive into a new directory. Open a terminal in the folder containing run_review.py. Use Python 3.10 or later and a local installation of Lean 4.19.0. The scripts need only the Python standard library and Lean with its bundled libraries. The script creates a temporary build directory. It does not install software or fetch dependencies.

    python run_review.py --lean

To give the path to Lean explicitly, use this form.

    python run_review.py --lean /absolute/path/to/lean

For a quick run of the Python controls alone, omit --lean. This skips compilation and the comparisons that require Lean output. Keep the source bytes unchanged when checking SHA256SUMS.txt, including the line endings.

## Where to begin

Manuscript.md supplies the reading text. The companion PDF has the page numbers. The hash below identifies the submitted PDF. A repository may redistribute a processed PDF with a different byte representation.

- SAIL_Last_Reversal_v1_0.pdf
- SHA-256 39ef545e21f57d0e8cb6228cc7af706777832c26808c3f2efc4ba32100d42f65

Theorem 1 deals with two permutations of the same indexed list. Theorem 4 deals with freely ordering two copies. In the latter, the two position classes can have different inventories. Theorem 2 gives a 26-wall counterexample to the converse of the weaving implication. Theorem 3 characterizes free order for the encoded lists by two bounded rows of signed steps.

| Question | Starting point in the sources |
| --- | --- |
| Strict interlacing and unrestricted order | ThreePartition.lean and SourceCheck.lean |
| Mirrored witnesses and deletion of a correction term | CommonMiddle.lean and Ablation.lean |
| Separation of the two restricted questions | Separation.lean |
| Two rows with possibly different reset counts | SignedRows.lean and UnequalRows.lean |
| Auxiliary construction, packing and padding | AuxReduction.lean, AuxPad.lean and AuxSize.lean |
| Optional input records and output restrictions | SourceCheck.lean and ClaudeControls.lean |
| Divisibility and the gap family on page 13 | Endpoint.lean and Perturbation.lean |

## Verification boundary

Build.txt is the reference transcript of a fresh Windows build. The script compiles 32 proof modules and checks the output of 106 selected axiom reports. The allowed axioms are propext, Classical.choice and Quot.sound. The transcript prints selected definitions and theorem types. RecordExamples.lean and CrossCheck.lean supply two executable comparisons outside the proof module count.

The formal reduction starts from an optional numeric record. Parsing strings, analysis of computation time, class membership, the source hardness result, the general nonexistence of a mirror for the example on page 6 and the continuous wall argument are written or cited. Lean verifies the discrete claims used for the page 13 family. Tests of finite inputs supplement the proofs.

- Python and Lean compare encoders on 289 instances with 76,416 output entries and on 16 optional records.
- The 284 small legal instances use exhaustive packing tests. Of these, 230 have positive witnesses checked against the recurrence. For the 54 negatives, the search stops at packing.
- Witness852.csv is the numerical order with unequal reset counts. The script regenerates and checks it.
- gap_check.py covers 1,620 parameter choices and computes the three four-wall maxima. sweep.py uses exact rational arithmetic for finite controls on the wall argument.

## Provenance

Michael S. Moniz directed the project. The manuscript identifies AI contributions from ChatGPT, Claude and Neon (Gemini). The two principal restrictions are distinct from the unrestricted problem studied by Zixuan He, DOI 10.5281/zenodo.25124372. The paper cites Lasse Rempe's question, the inventory construction of Newman, Röglin and Seif and the 3-Partition source. See page 14 for references and review status.

This package gathers the proof modules used in the v0.6 development. Two module headers were updated for release. The proof declarations are unchanged. The replay uses a flat source directory, and the Python checks have been selected for this preprint. All 106 selected axiom reports agree with the development build. The file list intentionally excludes private correspondence and third-party papers.
