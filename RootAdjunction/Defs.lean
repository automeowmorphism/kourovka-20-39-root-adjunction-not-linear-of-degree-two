module

public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! # Adjoining a root to a free group: definitions -/

@[expose] public section

open scoped MatrixGroups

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

end RootAdjunction
