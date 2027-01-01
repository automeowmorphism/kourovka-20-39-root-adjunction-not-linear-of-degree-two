module

public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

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

end RootAdjunction
