# Kourovka Notebook, Problem 20.39

[Paper](paper.pdf) · [Lean statement](RootAdjunctionChallenge.lean) · [Lean proof](RootAdjunction)

> This is an experiment with AI, mostly for learning. AI wrote the statements and proofs.

**Problem** (A. Jaikin-Zapirain, [Kourovka Notebook](https://arxiv.org/abs/1401.0300)): "Let F be a non-abelian finitely generated free group, 1 ≠ w ∈ F, and n ⩾ 1. Is the group ⟨F, t | tⁿ = w⟩ linear of degree 2 over a field of characteristic 0 if w is not a proper power in F?"

**Answer:** Not always. For the free group F on a and b and the word w = a⁴ba²b⁻¹, which is not a proper power, the group ⟨F, t | t² = w⟩ has no faithful representation by 2 × 2 matrices over any field.

## Details

- **Terms:** a group is linear of degree 2 over a field K if it is isomorphic to a subgroup of GL₂(K). An element is a proper power if it is vᵐ for some v and some m ≥ 2.
- **In Lean:** the answer above, for every field, with only mathlib as a dependency. Also that the group does not embed in PGL₂(K) for any field K, nor in PSL₂(ℝ).
- **Only on paper:** the same word works for every even n. This is a remark in the paper.
- **Not covered:** odd n ≥ 3, which words w give a group that is linear of degree 2, and matrices of larger size.
- **Known before:** Jaikin-Zapirain proved that all finitely generated subgroups of the free ℚ-group are linear over ℤ, which covers these groups. That theorem gives no uniform bound on the degree. The paper also mentions work of Button and of Liriano. Apart from the 2020 theorem mentioned below and its later version, as we read them, we found no earlier answer, but could not search everywhere.
- **Comparison:** the paper compares the theorem with work of Fine, Kreuzer, Moldenhauer, Rosenberger and Wienke on faithful real representations. As we read Theorem 2.4 of Fine, Moldenhauer and Rosenberger (2020), it does not agree with ours. We also translated its statement into Lean as we read it ([`Theorem24AsRead`](RootAdjunction/Theorem24AsRead.lean)), and Lean derives `False` from that translation. We may have misread a definition or an assumption.
- **Written by:** Claude Opus 5.6 wrote the proof, the Lean proof and the paper. GPT-6.3 Astra wrote the Lean statement. Not peer reviewed.

## Checking the Lean proof

[`RootAdjunctionChallenge.lean`](RootAdjunctionChallenge.lean) holds only the definitions and the statements, so that is the file to read. To build the proof:

    lake exe cache get
    lake build

To check that the proof matches the challenge file and uses only the standard axioms (needs `bubblewrap`):

    lake comparator --config comparator.json

If you're working on this problem, know of earlier work, or spot an error, please open an issue. Released under the [Apache 2.0 licence](LICENSE).
