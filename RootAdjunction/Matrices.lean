module

public import Mathlib

/-! # Two identities for 2 × 2 matrices -/

public section

open scoped MatrixGroups
open Matrix

namespace RootAdjunction

section Matrices

variable {K : Type*} [Field K]

/-- Cayley–Hamilton for 2 × 2 matrices. -/
theorem sq_eq (M : Matrix (Fin 2) (Fin 2) K) : M * M = M.trace • M - M.det • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

/-- If `X` and `Y` have equal trace and determinant, then `X (X - Y) Y = (det X) (X - Y)`. -/
theorem mul_sub_mul {X Y : Matrix (Fin 2) (Fin 2) K} (ht : X.trace = Y.trace)
    (hd : X.det = Y.det) : X * (X - Y) * Y = X.det • (X - Y) := by
  have h : X * (X - Y) * Y = X * X * Y - X * (Y * Y) := by noncomm_ring
  rw [h, sq_eq X, sq_eq Y, ht, hd]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub]
  abel

theorem trace_pow {X Y : Matrix (Fin 2) (Fin 2) K} (ht : X.trace = Y.trace)
    (hd : X.det = Y.det) : (X ^ 4 * Y ^ 2).trace = (X ^ 2 * Y ^ 4).trace := by
  have hs : (X * X).trace = (Y * Y).trace := by
    rw [sq_eq X, sq_eq Y, ht, hd]; simp [ht]
  have h := congr_arg Matrix.trace (mul_sub_mul (X := X * X) (Y := Y * Y) hs (by simp [hd]))
  have e : X * X * (X * X - Y * Y) * (Y * Y) = X ^ 4 * Y ^ 2 - X ^ 2 * Y ^ 4 := by noncomm_ring
  rw [e, trace_sub, trace_smul, trace_sub, hs, sub_self, smul_zero] at h
  exact sub_eq_zero.mp h

theorem add_mul_eq {X Y : Matrix (Fin 2) (Fin 2) K} (ht : X.trace = Y.trace)
    (hd : X.det = Y.det) :
    (X ^ 4 * Y ^ 2 + X.det ^ 3 • 1) * Y = X * (X ^ 2 * Y ^ 4 + X.det ^ 3 • 1) := by
  have h := mul_sub_mul ht hd
  have h3 : X ^ 3 * (X - Y) * Y ^ 3 = X.det ^ 3 • (X - Y) := by
    have e : X ^ 3 * (X - Y) * Y ^ 3 = X * (X * (X * (X - Y) * Y) * Y) * Y := by noncomm_ring
    rw [e, h, mul_smul_comm, smul_mul_assoc, h, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
      smul_mul_assoc, h, smul_smul, smul_smul]
    ring_nf
  have e : X ^ 3 * (X - Y) * Y ^ 3 = X ^ 4 * Y ^ 3 - X ^ 3 * Y ^ 4 := by noncomm_ring
  rw [e, smul_sub, sub_eq_sub_iff_add_eq_add] at h3
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  calc _ = X ^ 4 * Y ^ 3 + X.det ^ 3 • Y := by noncomm_ring
    _ = X.det ^ 3 • X + X ^ 3 * Y ^ 4 := h3
    _ = _ := by rw [add_comm]; noncomm_ring

end Matrices

section Relations

variable {K : Type*} [Field K]

/-- The case `det s = (det x) ^ 3`. -/
theorem word_pos {x y s : GL (Fin 2) K} (ht : x.val.trace = y.val.trace)
    (hd : x.val.det = y.val.det) (hs : s ^ 2 = x ^ 4 * y ^ 2) (h0 : s.val.trace ≠ 0)
    (hdet : s.val.det = x.val.det ^ 3) : s * (y * x⁻¹) * s = x ^ 3 * y ^ 3 := by
  have hs' : s.val * s.val = x.val ^ 4 * y.val ^ 2 := by
    simpa [pow_two s] using congr_arg Units.val hs
  have hx : x.val.det ≠ 0 := x.det.ne_zero
  have hσ : s.val.trace • s.val = x.val ^ 4 * y.val ^ 2 + x.val.det ^ 3 • 1 := by
    rw [← hs', sq_eq s.val, hdet, sub_add_cancel]
  set n : GL (Fin 2) K := x⁻¹ * s * y with hn
  have hxn : x.val * n.val = s.val * y.val := by
    rw [← Units.val_mul, ← Units.val_mul, hn]; congr 1; group
  have hN : s.val.trace • n.val = x.val ^ 2 * y.val ^ 4 + x.val.det ^ 3 • 1 := by
    have h : x.val * (s.val.trace • n.val) = x.val * (x.val ^ 2 * y.val ^ 4 + x.val.det ^ 3 • 1) := by
      rw [← add_mul_eq ht hd, ← hσ, mul_smul_comm, hxn, smul_mul_assoc]
    exact x.isUnit.mul_left_cancel h
  have hnd : n.val.det = x.val.det ^ 3 := by
    have h := congr_arg Matrix.det hxn
    rw [det_mul, det_mul, hdet, ← hd, mul_comm (x.val.det ^ 3)] at h
    exact mul_left_cancel₀ hx h
  have hnt : n.val.trace = s.val.trace := by
    have h1 := congr_arg Matrix.trace hσ
    have h2 := congr_arg Matrix.trace hN
    rw [trace_add, trace_smul, smul_eq_mul] at h1 h2
    rw [← trace_pow ht hd, ← h1] at h2
    exact mul_left_cancel₀ h0 h2
  have hn2 : n * n = x ^ 2 * y ^ 4 := by
    apply Units.ext
    rw [Units.val_mul, sq_eq n.val, hnt, hN, hnd]
    simp
  calc s * (y * x⁻¹) * s = x * (n * n) * y⁻¹ := by rw [hn]; group
    _ = x ^ 3 * y ^ 3 := by rw [hn2]; group

/-- The case `det s = -(det x) ^ 3`. -/
theorem word_neg {x y s : GL (Fin 2) K}
    (hd : x.val.det = y.val.det) (hs : s ^ 2 = x ^ 4 * y ^ 2) (h0 : s.val.trace ≠ 0)
    (hdet : s.val.det = -x.val.det ^ 3) : s * (y⁻¹ * x⁻¹ ^ 2) * s = x ^ 2 * y := by
  have hs' : s.val * s.val = x.val ^ 4 * y.val ^ 2 := by
    simpa [pow_two s] using congr_arg Units.val hs
  have hx : x.val.det ≠ 0 := x.det.ne_zero
  have hσ : s.val.trace • s.val = x.val ^ 4 * y.val ^ 2 - x.val.det ^ 3 • 1 := by
    rw [← hs', sq_eq s.val, hdet]; simp
  set h : GL (Fin 2) K := x ^ 2 * y with hh
  set z : GL (Fin 2) K := s * h⁻¹ with hz
  have hhd : h.val.det = x.val.det ^ 3 := by
    simp [hh, ← hd]; ring
  have hzh : z.val * h.val = s.val := by
    rw [← Units.val_mul, hz]; congr 1; group
  have hzd : z.val.det = -1 := by
    have e := congr_arg Matrix.det hzh
    rw [det_mul, hhd, hdet, neg_eq_neg_one_mul] at e
    exact mul_right_cancel₀ (pow_ne_zero 3 hx) e
  have hzt : z.val.trace = 0 := by
    have e1 : s.val.trace • z.val = (x ^ 2 * h * (x ^ 2)⁻¹).val - x.val.det ^ 3 • (h⁻¹).val := by
      have e : (s.val.trace • z.val) * h.val =
          ((x ^ 2 * h * (x ^ 2)⁻¹).val - x.val.det ^ 3 • (h⁻¹).val) * h.val := by
        rw [smul_mul_assoc, hzh, hσ, sub_mul, smul_mul_assoc, ← Units.val_mul, ← Units.val_mul]
        have e2 : x ^ 2 * h * (x ^ 2)⁻¹ * h = x ^ 4 * y ^ 2 := by rw [hh, pow_two y]; group
        rw [e2]; simp
      exact h.isUnit.mul_right_cancel e
    have e3 : x.val.det ^ 3 • (h⁻¹).val = h.val.trace • 1 - h.val := by
      have e : (x.val.det ^ 3 • (h⁻¹).val) * h.val = (h.val.trace • 1 - h.val) * h.val := by
        rw [smul_mul_assoc, ← Units.val_mul, sub_mul, sq_eq h.val, hhd]; simp
      exact h.isUnit.mul_right_cancel e
    have e4 : (x ^ 2 * h * (x ^ 2)⁻¹).val.trace = h.val.trace := by
      rw [Units.val_mul, Matrix.trace_mul_comm, ← Units.val_mul]; congr 2; group
    have e5 := congr_arg Matrix.trace e1
    rw [e3, trace_smul, trace_sub, e4, trace_sub, trace_smul, trace_one] at e5
    simp only [smul_eq_mul, Fintype.card_fin] at e5
    have : s.val.trace * z.val.trace = 0 := by rw [e5]; push_cast; ring
    exact (mul_eq_zero.mp this).resolve_left h0
  have hz2 : z * z = 1 := by
    apply Units.ext
    rw [Units.val_mul, sq_eq z.val, hzt, hzd]; simp
  calc s * (y⁻¹ * x⁻¹ ^ 2) * s = z * z * h := by rw [hz, hh]; group
    _ = h := by rw [hz2, one_mul]

/-- If `s ^ 2 = x ^ 4 * y ^ 2` with `x = a` and `y = b * a * b⁻¹` in `GL₂(K)`, one of three
further relations holds. -/
theorem relation (a b s : GL (Fin 2) K) (hs : s ^ 2 = a ^ 4 * (b * a * b⁻¹) ^ 2) :
    s ^ 2 * b = b * s ^ 2 ∨ s * (b * a * b⁻¹ * a⁻¹) * s = a ^ 3 * (b * a * b⁻¹) ^ 3 ∨
      s * ((b * a * b⁻¹)⁻¹ * a⁻¹ ^ 2) * s = a ^ 2 * (b * a * b⁻¹) := by
  have ht : a.val.trace = (b * a * b⁻¹).val.trace := by
    rw [Units.val_mul, Matrix.trace_mul_comm, ← Units.val_mul]; congr 2; group
  have hd : a.val.det = (b * a * b⁻¹).val.det := by
    have : (b * a * b⁻¹).det = a.det := by simp [mul_comm]
    exact (congr_arg Units.val this).symm
  by_cases h0 : s.val.trace = 0
  · left
    apply Units.ext
    simp only [Units.val_mul, pow_two, sq_eq s.val, h0]
    simp
  · right
    have h2 : s.val.det ^ 2 = (a.val.det ^ 3) ^ 2 := by
      have := congr_arg (fun g : GL (Fin 2) K ↦ g.val.det) hs
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, det_pow, det_mul] at this hd
      rw [this, ← hd]; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h | h
    · exact Or.inl (word_pos ht hd hs h0 h)
    · exact Or.inr (word_neg hd hs h0 h)

end Relations

end RootAdjunction
