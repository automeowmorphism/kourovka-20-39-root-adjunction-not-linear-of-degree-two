module

public import RootAdjunction.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import RootAdjunction.Main
import RootAdjunction.Matrices
import Mathlib

/-! # The same group does not embed in `PGL₂(K)` or `PSL₂(ℝ)` -/

public section

open Matrix Matrix.ProjGenLinGroup
open scoped MatrixGroups

universe u

namespace RootAdjunction

/-- `relation` in `PGL₂(K)`, for `K` algebraically closed. -/
theorem relation_mk_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K] (a b s : GL (Fin 2) K)
    (hs : (mk s : PGL(2, K)) ^ 2 = mk (a ^ 4 * (b * a * b⁻¹) ^ 2)) :
    (mk (s ^ 2 * b) : PGL(2, K)) = mk (b * s ^ 2) ∨
      (mk (s * (b * a * b⁻¹ * a⁻¹) * s) : PGL(2, K)) = mk (a ^ 3 * (b * a * b⁻¹) ^ 3) ∨
      (mk (s * ((b * a * b⁻¹)⁻¹ * a⁻¹ ^ 2) * s) : PGL(2, K)) = mk (a ^ 2 * (b * a * b⁻¹)) := by
  rw [← map_pow, mk_eq_mk_iff] at hs
  obtain ⟨u, hu⟩ := hs
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (u : K) (n := 2) (by norm_num)
  have hv0 : v ≠ 0 := by rintro rfl; exact u.ne_zero (by simpa using hv.symm)
  have huv : Units.mk0 v hv0 ^ 2 = u := Units.ext (by simpa using hv)
  set d : GL (Fin 2) K := .scalar (Fin 2) (Units.mk0 v hv0) with hd
  have hc : Commute s d := by
    have : d ∈ Subgroup.center (GL (Fin 2) K) := by
      rw [← mk_eq_one, hd, mk_scalar]
    exact Subgroup.mem_center_iff.mp this s
  have h2 : (s * d) ^ 2 = a ^ 4 * (b * a * b⁻¹) ^ 2 := by
    rw [hc.mul_pow, ← hu, hd, ← map_pow, huv]
  have hm : (mk (s * d) : PGL(2, K)) = mk s := by rw [map_mul, hd, mk_scalar, mul_one]
  rcases relation a b (s * d) h2 with h | h | h
  · left; simpa only [map_mul, map_pow, hm] using congr_arg (mk (n := Fin 2)) h
  · right; left; simpa only [map_mul, map_pow, map_inv, hm] using congr_arg (mk (n := Fin 2)) h
  · right; right; simpa only [map_mul, map_pow, map_inv, hm] using congr_arg (mk (n := Fin 2)) h

/-- If two matrices over `K` agree up to a scalar over the algebraic closure, then they agree up to
a scalar over `K`. -/
theorem mk_eq_of_mk_map_eq {K : Type*} [Field K] {g h : GL (Fin 2) K}
    (e : (mk (GeneralLinearGroup.map (algebraMap K (AlgebraicClosure K)) g) :
      PGL(2, AlgebraicClosure K)) = mk (GeneralLinearGroup.map (algebraMap K _) h)) :
    (mk g : PGL(2, K)) = mk h := by
  have hi : Function.Injective
      (GeneralLinearGroup.map (n := Fin 2) (algebraMap K (AlgebraicClosure K))) := by
    intro x y hxy
    ext i j
    have := congr_arg (fun m : GL (Fin 2) (AlgebraicClosure K) ↦ m.val i j) hxy
    exact (algebraMap K (AlgebraicClosure K)).injective (by simpa using this)
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul, ← map_inv, ← map_mul, mk_eq_one,
    Subgroup.mem_center_iff] at e
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul, mk_eq_one, Subgroup.mem_center_iff]
  intro x
  apply hi
  simpa only [map_mul] using e (GeneralLinearGroup.map (algebraMap K _) x)

/-- `relation` in `PGL₂(K)`. -/
theorem relation_pgl {K : Type*} [Field K] (a b s : PGL(2, K))
    (hs : s ^ 2 = a ^ 4 * (b * a * b⁻¹) ^ 2) :
    s ^ 2 * b = b * s ^ 2 ∨ s * (b * a * b⁻¹ * a⁻¹) * s = a ^ 3 * (b * a * b⁻¹) ^ 3 ∨
      s * ((b * a * b⁻¹)⁻¹ * a⁻¹ ^ 2) * s = a ^ 2 * (b * a * b⁻¹) := by
  obtain ⟨a, rfl⟩ := mk_surjective a
  obtain ⟨b, rfl⟩ := mk_surjective b
  obtain ⟨s, rfl⟩ := mk_surjective s
  let f := GeneralLinearGroup.map (n := Fin 2) (algebraMap K (AlgebraicClosure K))
  have hf : (mk (f s) : PGL(2, AlgebraicClosure K)) ^ 2 =
      mk (f a ^ 4 * (f b * f a * (f b)⁻¹) ^ 2) := by
    simp only [← map_mul, ← map_pow, ← map_inv, mk_eq_mk_iff] at hs ⊢
    obtain ⟨u, hu⟩ := hs
    refine ⟨Units.map (algebraMap K (AlgebraicClosure K)).toMonoidHom u, ?_⟩
    rw [← hu, map_mul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [f]
  simp only [← map_mul, ← map_pow, ← map_inv]
  rcases relation_mk_of_isAlgClosed (f a) (f b) (f s) hf with h | h | h
  · exact .inl (mk_eq_of_mk_map_eq (by simpa only [map_mul, map_pow, map_inv] using h))
  · exact .inr (.inl (mk_eq_of_mk_map_eq (by simpa only [map_mul, map_pow, map_inv] using h)))
  · exact .inr (.inr (mk_eq_of_mk_map_eq (by simpa only [map_mul, map_pow, map_inv] using h)))

/-- Let `F` be free on `a` and `b`, and let `w = a⁴ba²b⁻¹`. The group `⟨F, t | t² = w⟩` does not
embed in `PGL₂(K)` for any field `K`. -/
theorem not_embeds_in_pgl :
    let a := FreeGroup.of (0 : Fin 2)
    let b := FreeGroup.of (1 : Fin 2)
    let w := a ^ 4 * b * a ^ 2 * b⁻¹
    ∀ (K : Type u) [Field K],
      ¬ ∃ ρ : AdjoinNthRoot w 2 →* PGL(2, K), Function.Injective ρ :=
  fun _ _ ⟨ρ, hρ⟩ ↦ not_injective relation_pgl ρ hρ

/-- Let `F` be free on `a` and `b`, and let `w = a⁴ba²b⁻¹`. The group `⟨F, t | t² = w⟩` does not
embed in `PSL₂(ℝ)`. -/
theorem not_embeds_in_psl_real :
    let a := FreeGroup.of (0 : Fin 2)
    let b := FreeGroup.of (1 : Fin 2)
    let w := a ^ 4 * b * a ^ 2 * b⁻¹
    ¬ ∃ ρ : AdjoinNthRoot w 2 →* PSL(2, ℝ), Function.Injective ρ :=
  fun ⟨ρ, hρ⟩ ↦ not_embeds_in_pgl ℝ
    ⟨ProjectiveSpecialLinearGroup.toPGL.comp ρ,
      ProjectiveSpecialLinearGroup.toPGL_injective.comp hρ⟩

end RootAdjunction
