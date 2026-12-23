import Mathlib

namespace Wilde

variable {F : Type*} [Field F]

def shear (t : F) : Matrix (Fin 2) (Fin 2) F := !![1, 0; t, 1]

private theorem first_entry (M : Matrix (Fin 2) (Fin 2) F) (t : F) :
    (shear t * M * shear (-t)) 0 0 = M 0 0 - M 0 1 * t := by
  simp [shear, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  ring

private theorem second_entry (M : Matrix (Fin 2) (Fin 2) F) (t : F) :
    (shear t * M * shear (-t)) 1 0 =
      M 1 0 + (M 0 0 - M 1 1) * t - M 0 1 * t ^ 2 := by
  simp [shear, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  ring

theorem shear_constraint_at_three (M : Matrix (Fin 2) (Fin 2) F) (k t : F)
    (t_ne_zero : t ≠ 0) (t_ne_one : t ≠ 1)
    (atZero : (shear (0 : F) * M * shear (-(0 : F))) 1 0 = k * (shear (0 : F) * M * shear (-(0 : F))) 0 0)
    (atOne : (shear (1 : F) * M * shear (-(1 : F))) 1 0 = k * (shear (1 : F) * M * shear (-(1 : F))) 0 0)
    (atThird : (shear t * M * shear (-t)) 1 0 = k * (shear t * M * shear (-t)) 0 0) :
    ∃ a : F, M = a • shear k := by
  have entry10 : M 1 0 = k * M 0 0 := by
    simp only [first_entry, second_entry] at atZero
    simpa using atZero
  have one : M 1 0 + (M 0 0 - M 1 1) * (1 : F) - M 0 1 * 1 ^ 2 =
      k * (M 0 0 - M 0 1 * 1) := by
    simpa only [first_entry, second_entry] using atOne
  have third : M 1 0 + (M 0 0 - M 1 1) * t - M 0 1 * t ^ 2 =
      k * (M 0 0 - M 0 1 * t) := by
    simpa only [first_entry, second_entry] using atThird
  have entry01 : M 0 1 = 0 := by
    have h : M 0 1 * (t * (t - 1)) = 0 := by
      linear_combination t * one - third - (t - 1) * entry10
    exact (mul_eq_zero.mp h).resolve_right (mul_ne_zero t_ne_zero (sub_ne_zero.mpr t_ne_one))
  have entry11 : M 1 1 = M 0 0 := by
    rw [entry01] at one
    linear_combination entry10 - one
  refine ⟨M 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shear, entry01, entry10, entry11, mul_comm]

theorem shear_constraint_iff_of_third_parameter {t : F} (t_ne_zero : t ≠ 0) (t_ne_one : t ≠ 1)
    (M : Matrix (Fin 2) (Fin 2) F) (k : F) :
    (∀ t : F, (shear t * M * shear (-t)) 1 0 = k * (shear t * M * shear (-t)) 0 0) ↔
      ∃ a : F, M = a • shear k := by
  constructor
  · intro onLine
    exact shear_constraint_at_three M k t t_ne_zero t_ne_one (onLine 0) (onLine 1) (onLine t)
  · rintro ⟨a, rfl⟩ t
    rw [first_entry, second_entry]
    simp [shear, mul_comm]

theorem shear_constraint_iff (two_ne_zero : (2 : F) ≠ 0)
    (M : Matrix (Fin 2) (Fin 2) F) (k : F) :
    (∀ t : F, (shear t * M * shear (-t)) 1 0 = k * (shear t * M * shear (-t)) 0 0) ↔
      ∃ a : F, M = a • shear k := by
  refine shear_constraint_iff_of_third_parameter (t := -1) (neg_ne_zero.mpr one_ne_zero) ?_ M k
  intro h
  apply two_ne_zero
  linear_combination -h

theorem det_of_shear_constraint (two_ne_zero : (2 : F) ≠ 0)
    (M : Matrix (Fin 2) (Fin 2) F) (k : F)
    (onLine : ∀ t : F, (shear t * M * shear (-t)) 1 0 =
      k * (shear t * M * shear (-t)) 0 0) : M.det = M 0 0 ^ 2 := by
  obtain ⟨a, rfl⟩ := (shear_constraint_iff two_ne_zero M k).mp onLine
  simp [shear, Matrix.det_fin_two, pow_two]

end Wilde

#print axioms Wilde.shear_constraint_iff
#print axioms Wilde.det_of_shear_constraint

#print axioms Wilde.shear_constraint_at_three
#print axioms Wilde.shear_constraint_iff_of_third_parameter
