module

public import RootAdjunction.Defs
import RootAdjunction.Matrices

/-! # A square root that is not linear of degree 2 -/

public section

universe u

namespace RootAdjunction

/-- The word `a⁴ba²b⁻¹` is neither a square nor a cube in suitable finite groups. -/
theorem not_isProperPower : ¬ IsProperPower
    (FreeGroup.of (0 : Fin 2) ^ 4 * FreeGroup.of 1 * FreeGroup.of 0 ^ 2 * (FreeGroup.of 1)⁻¹) := by
  rintro ⟨v, m, hm, h⟩
  have h6 : (m : ℤ) ∣ 6 := by
    have e := congr_arg (FreeGroup.lift ![Multiplicative.ofAdd (1 : ℤ), 1]) h
    simp only [map_mul, map_pow, map_inv, FreeGroup.lift_apply_of] at e
    refine ⟨(FreeGroup.lift ![Multiplicative.ofAdd (1 : ℤ), 1] v).toAdd, ?_⟩
    have := congr_arg Multiplicative.toAdd e
    simpa using this
  have hm6 : m ∣ 6 := by exact_mod_cast h6
  have h23 : 2 ∣ m ∨ 3 ∣ m := by
    have := Nat.le_of_dvd (by norm_num) hm6
    interval_cases m <;> omega
  rcases h23 with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · let f : Fin 2 → alternatingGroup (Fin 4) :=
      ![⟨c[0, 1, 2], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
        ⟨c[0, 1] * c[2, 3], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩]
    have e := congr_arg (FreeGroup.lift f) h
    rw [mul_comm, pow_mul, map_pow] at e
    simp only [map_mul, map_pow, map_inv, FreeGroup.lift_apply_of] at e
    revert e
    generalize FreeGroup.lift f v ^ k = u
    revert u
    decide
  · let f : Fin 2 → Equiv.Perm (Fin 3) := ![c[0, 1, 2], c[0, 1]]
    have e := congr_arg (FreeGroup.lift f) h
    rw [mul_comm, pow_mul, map_pow] at e
    simp only [map_mul, map_pow, map_inv, FreeGroup.lift_apply_of] at e
    revert e
    generalize FreeGroup.lift f v ^ k = u
    revert u
    decide

/-- Images of `t`, `a` and `b` in the symmetric group on six letters. In this quotient none of
the three relations of `relation` holds. -/
def perm : Option (Fin 2) → Equiv.Perm (Fin 6)
  | none => c[0, 2, 4, 5, 1]
  | some 0 => c[1, 3, 5, 2, 4]
  | some 1 => c[0, 2, 5, 1]

/-- No homomorphism from `⟨F, t | t² = a⁴ba²b⁻¹⟩` to `H` is injective if `relation` holds in `H`. -/
theorem not_injective {H : Type*} [Group H]
    (hH : ∀ a b s : H, s ^ 2 = a ^ 4 * (b * a * b⁻¹) ^ 2 →
      s ^ 2 * b = b * s ^ 2 ∨ s * (b * a * b⁻¹ * a⁻¹) * s = a ^ 3 * (b * a * b⁻¹) ^ 3 ∨
        s * ((b * a * b⁻¹)⁻¹ * a⁻¹ ^ 2) * s = a ^ 2 * (b * a * b⁻¹)) :
    let a := FreeGroup.of (0 : Fin 2)
    let b := FreeGroup.of (1 : Fin 2)
    let w := a ^ 4 * b * a ^ 2 * b⁻¹
    ∀ ρ : AdjoinNthRoot w 2 →* H, ¬ Function.Injective ρ := by
  intro a b w ρ hρ
  have hrel : ∀ r ∈ ({FreeGroup.of none ^ 2 * (FreeGroup.map some w)⁻¹} :
      Set (FreeGroup (Option (Fin 2)))), FreeGroup.lift perm r = 1 := by
    rintro r rfl
    simp only [w, a, b, map_mul, map_pow, map_inv, FreeGroup.map.of, FreeGroup.lift_apply_of]
    decide +kernel
  let ψ : AdjoinNthRoot w 2 →* Equiv.Perm (Fin 6) := PresentedGroup.toGroup hrel
  let g : Option (Fin 2) → AdjoinNthRoot w 2 := PresentedGroup.of
  have hψ (o) : ψ (g o) = perm o := PresentedGroup.toGroup.of hrel
  have hg : g none ^ 2 = g (some 0) ^ 4 * (g (some 1) * g (some 0) * (g (some 1))⁻¹) ^ 2 := by
    have h := PresentedGroup.one_of_mem
      (rels := {FreeGroup.of none ^ 2 * (FreeGroup.map some w)⁻¹}) rfl
    simp only [w, a, b, map_mul, map_pow, map_inv, FreeGroup.map.of, mul_inv_eq_one] at h
    rw [conj_pow]
    simpa [g, PresentedGroup.of, mul_assoc] using h
  have hs := congr_arg ρ hg
  simp only [map_mul, map_pow, map_inv] at hs
  rcases hH _ _ _ hs with h | h | h <;>
  · simp only [← map_mul, ← map_pow, ← map_inv] at h
    have e := congr_arg ψ (hρ h)
    simp only [map_mul, map_pow, map_inv, hψ] at e
    revert e
    decide +kernel

/-- Let `F` be free on `a` and `b`. The word `w = a⁴ba²b⁻¹` is not a proper power, and
`⟨F, t | t² = w⟩` is not linear of degree 2 over any field. -/
theorem not_linear_of_degree_two :
    let a := FreeGroup.of (0 : Fin 2)
    let b := FreeGroup.of (1 : Fin 2)
    let w := a ^ 4 * b * a ^ 2 * b⁻¹
    1 ≠ w ∧ ¬ IsProperPower w ∧
      ∀ (K : Type u) [Field K], ¬ IsLinearOfDegreeTwo (AdjoinNthRoot w 2) K := by
  intro a b w
  refine ⟨fun h ↦ not_isProperPower ⟨1, 2, le_rfl, by rw [one_pow]; exact h.symm⟩,
    not_isProperPower, fun K _ ⟨ρ, hρ⟩ ↦ not_injective relation ρ hρ⟩

end RootAdjunction
