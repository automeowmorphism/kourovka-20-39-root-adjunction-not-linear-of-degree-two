module

public import RootAdjunction.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import RootAdjunction.Main
import RootAdjunction.Projective
import Mathlib

/-! # Theorem 2.4 of Fine, Moldenhauer and Rosenberger (2020), as we read it

B. Fine, A. Moldenhauer and G. Rosenberger, *Faithful real representations of groups of F-type*,
Int. J. Group Theory 9 (2020), 143–155. We may have misread a definition or an assumption. -/

@[expose] public section

open scoped MatrixGroups

namespace RootAdjunction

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

/-- A primitive element is sent to a generator of `ℤ` by some homomorphism. -/
theorem IsPrimitive.exists_hom {G : Type} [Group G] {u : G} (h : IsPrimitive u) :
    ∃ f : G →* Multiplicative ℤ, (f u).toAdd = 1 := by
  obtain ⟨ι, B, i, rfl⟩ := h
  exact ⟨B.lift fun _ ↦ Multiplicative.ofAdd 1, by simp⟩

/-- Lean derives `False` from Theorem 2.4 as we read it, with `u = a⁴ba²b⁻¹` and `v = t²`. -/
theorem false_of_theorem24AsRead (h : Theorem24AsRead) : False := by
  let a := FreeGroup.of (0 : Fin 2)
  let b := FreeGroup.of (1 : Fin 2)
  let t := FreeGroup.of (0 : Fin 1)
  obtain ⟨h1, hp, -⟩ := not_linear_of_degree_two.{0}
  have hu : ¬ IsPrimitive (a ^ 4 * b * a ^ 2 * b⁻¹) := by
    intro hu
    obtain ⟨f, hf⟩ := hu.exists_hom
    simp only [map_mul, map_pow, map_inv, toAdd_mul, toAdd_pow, toAdd_inv,
      nsmul_eq_mul, Nat.cast_ofNat] at hf
    omega
  have hv : ¬ IsPrimitive (t ^ 2) := by
    intro hv
    obtain ⟨f, hf⟩ := hv.exists_hom
    simp only [map_pow, toAdd_pow, nsmul_eq_mul, Nat.cast_ofNat] at hf
    omega
  have ht : t ^ 2 ≠ 1 := by decide
  obtain ⟨φ, hφ⟩ := h 2 1 (by norm_num) le_rfl (a ^ 4 * b * a ^ 2 * b⁻¹) (t ^ 2)
    (by rw [FreeGroup.isCyclicallyReduced_iff, FreeGroup.IsReduced]; decide)
    (by rw [FreeGroup.isCyclicallyReduced_iff, FreeGroup.IsReduced]; decide)
    (Ne.symm h1) hu ht hv (.inl hp)
  -- the group with `t² = w` is the group with `w = t²`
  let G := AdjoinNthRoot (a ^ 4 * b * a ^ 2 * b⁻¹) 2
  let P := CyclicallyPinched (a ^ 4 * b * a ^ 2 * b⁻¹) (t ^ 2)
  let p : Option (Fin 2) → P := fun o ↦ PresentedGroup.of (o.elim (.inr 0) .inl)
  let q : Fin 2 ⊕ Fin 1 → G := Sum.elim (fun i ↦ PresentedGroup.of (some i))
    (fun _ ↦ PresentedGroup.of none)
  have hP : p (some 0) ^ 4 * p (some 1) * p (some 0) ^ 2 * (p (some 1))⁻¹ = p none ^ 2 := by
    have e : PresentedGroup.mk _ _ = (1 : P) := PresentedGroup.one_of_mem rfl
    simp only [a, b, t, map_mul, map_pow, map_inv, FreeGroup.map.of, mul_inv_eq_one] at e
    simpa [p, PresentedGroup.of] using e
  have hG : q (.inr 0) ^ 2 = q (.inl 0) ^ 4 * q (.inl 1) * q (.inl 0) ^ 2 * (q (.inl 1))⁻¹ := by
    have e : PresentedGroup.mk _ _ = (1 : G) := PresentedGroup.one_of_mem rfl
    simp only [a, b, map_mul, map_pow, map_inv, FreeGroup.map.of, mul_inv_eq_one] at e
    simpa [q, PresentedGroup.of] using e
  have hf : ∀ r ∈ ({FreeGroup.of none ^ 2 * (FreeGroup.map some (a ^ 4 * b * a ^ 2 * b⁻¹))⁻¹} :
      Set (FreeGroup (Option (Fin 2)))), FreeGroup.lift p r = 1 := by
    rintro r rfl
    simp only [a, b, map_mul, map_pow, map_inv, FreeGroup.map.of, FreeGroup.lift_apply_of]
    rw [hP, mul_inv_cancel]
  have hg : ∀ r ∈ ({FreeGroup.map .inl (a ^ 4 * b * a ^ 2 * b⁻¹) * (FreeGroup.map .inr (t ^ 2))⁻¹} :
      Set (FreeGroup (Fin 2 ⊕ Fin 1))), FreeGroup.lift q r = 1 := by
    rintro r rfl
    simp only [a, b, t, map_mul, map_pow, map_inv, FreeGroup.map.of, FreeGroup.lift_apply_of]
    rw [hG, mul_inv_cancel]
  let f : G →* P := PresentedGroup.toGroup hf
  let g : P →* G := PresentedGroup.toGroup hg
  have hf' (o) : f (PresentedGroup.of o) = p o := PresentedGroup.toGroup.of hf
  have hg' (o) : g (PresentedGroup.of o) = q o := PresentedGroup.toGroup.of hg
  have hgf : g.comp f = .id G := by
    apply PresentedGroup.ext
    rintro (_ | i)
    · exact (congr_arg g (hf' none)).trans (hg' (.inr 0))
    · exact (congr_arg g (hf' (some i))).trans (hg' (.inl i))
  refine not_embeds_in_psl_real ⟨φ.comp f, hφ.comp ?_⟩
  exact Function.LeftInverse.injective (g := g) fun x ↦ DFunLike.congr_fun hgf x

end RootAdjunction
