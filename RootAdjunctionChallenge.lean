module

public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective

@[expose] public section

open scoped MatrixGroups

universe u

namespace RootAdjunction

/-- `w` is a proper power if `w = v ^ m` for some `m ≥ 2`. -/
def IsProperPower {G : Type*} [Group G] (w : G) : Prop :=
  ∃ (v : G) (m : ℕ), 2 ≤ m ∧ w = v ^ m

/-- The group `⟨F, t | t ^ n = w⟩`, where `F` is the free group on `α`. -/
abbrev AdjoinNthRoot {α : Type*} (w : FreeGroup α) (n : ℕ) :=
  let t := FreeGroup.of (none : Option α)
  let ι := FreeGroup.map (some : α → Option α)
  PresentedGroup {t ^ n * (ι w)⁻¹}

/-- A group is linear of degree 2 over `K` if it has a faithful representation in `GL₂(K)`. -/
def IsLinearOfDegreeTwo (G : Type*) [Group G] (K : Type*) [Field K] : Prop :=
  ∃ ρ : G →* GL (Fin 2) K, Function.Injective ρ

/-- Let `F` be free on `a` and `b`. The word `w = a⁴ba²b⁻¹` is not a proper power, and
`⟨F, t | t² = w⟩` is not linear of degree 2 over any field. -/
theorem not_linear_of_degree_two :
    let a := FreeGroup.of (0 : Fin 2)
    let b := FreeGroup.of (1 : Fin 2)
    let w := a ^ 4 * b * a ^ 2 * b⁻¹
    1 ≠ w ∧ ¬ IsProperPower w ∧
      ∀ (K : Type u) [Field K], ¬ IsLinearOfDegreeTwo (AdjoinNthRoot w 2) K := by
  sorry

/-- Let `F` be free on `a` and `b`, and let `w = a⁴ba²b⁻¹`. The group `⟨F, t | t² = w⟩` does not
embed in `PGL₂(K)` for any field `K`. -/
theorem not_embeds_in_pgl :
    let a := FreeGroup.of (0 : Fin 2)
    let b := FreeGroup.of (1 : Fin 2)
    let w := a ^ 4 * b * a ^ 2 * b⁻¹
    ∀ (K : Type u) [Field K],
      ¬ ∃ ρ : AdjoinNthRoot w 2 →* PGL(2, K), Function.Injective ρ := by
  sorry

/-- Let `F` be free on `a` and `b`, and let `w = a⁴ba²b⁻¹`. The group `⟨F, t | t² = w⟩` does not
embed in `PSL₂(ℝ)`. -/
theorem not_embeds_in_psl_real :
    let a := FreeGroup.of (0 : Fin 2)
    let b := FreeGroup.of (1 : Fin 2)
    let w := a ^ 4 * b * a ^ 2 * b⁻¹
    ¬ ∃ ρ : AdjoinNthRoot w 2 →* PSL(2, ℝ), Function.Injective ρ := by
  sorry

/-- An element is primitive if it is part of a free basis. -/
def IsPrimitive {G : Type} [Group G] (u : G) : Prop :=
  ∃ (ι : Type) (B : FreeGroupBasis ι G) (i : ι), B i = u

/-- The group `⟨a₁, …, aₘ, b₁, …, bₙ; u = v⟩`. -/
abbrev CyclicallyPinched {m n : ℕ}
    (u : FreeGroup (Fin m)) (v : FreeGroup (Fin n)) :=
  let ιa := FreeGroup.map (Sum.inl : Fin m → Fin m ⊕ Fin n)
  let ιb := FreeGroup.map (Sum.inr : Fin n → Fin m ⊕ Fin n)
  PresentedGroup {ιa u * (ιb v)⁻¹}

/-- Theorem 2.4 as we read it. The words are also asked to be cyclically reduced, as in the paper's
definition of these groups. -/
def Theorem24AsRead : Prop :=
  ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n →
    ∀ (u : FreeGroup (Fin m)) (v : FreeGroup (Fin n)),
      FreeGroup.IsCyclicallyReduced u.toWord →
      FreeGroup.IsCyclicallyReduced v.toWord →
      u ≠ 1 → ¬ IsPrimitive u → v ≠ 1 → ¬ IsPrimitive v →
      ¬ IsProperPower u ∨ ¬ IsProperPower v →
      ∃ φ : CyclicallyPinched u v →* PSL(2, ℝ), Function.Injective φ

/-- Lean derives `False` from Theorem 2.4 as we read it, with `u = a⁴ba²b⁻¹` and `v = t²`. -/
theorem false_of_theorem24AsRead (h : Theorem24AsRead) : False := by
  sorry

end RootAdjunction
