import Mathlib

namespace Wilde

open Matrix

variable {F : Type*} [Field F]

/-- A map from the one-dimensional middle block to the first block, with an
arbitrary direct map from the last block to the first. -/
def firstLift (u : Fin 2 → F) (A : Matrix (Fin 2) (Fin 2) F) : Matrix (Fin 5) (Fin 5) F :=
  !![0, 0, u 0, A 0 0, A 0 1;
     0, 0, u 1, A 1 0, A 1 1;
     0, 0, 0, 0, 0;
     0, 0, 0, 0, 0;
     0, 0, 0, 0, 0]

/-- A map from the last block to the one-dimensional middle block, with an
arbitrary direct map from the last block to the first. -/
def secondLift (v : Fin 2 → F) (B : Matrix (Fin 2) (Fin 2) F) : Matrix (Fin 5) (Fin 5) F :=
  !![0, 0, 0, B 0 0, B 0 1;
     0, 0, 0, B 1 0, B 1 1;
     0, 0, 0, v 0, v 1;
     0, 0, 0, 0, 0;
     0, 0, 0, 0, 0]

/-- Embed a map from the last block to the first block. -/
def corner (C : Matrix (Fin 2) (Fin 2) F) : Matrix (Fin 5) (Fin 5) F :=
  !![0, 0, 0, C 0 0, C 0 1;
     0, 0, 0, C 1 0, C 1 1;
     0, 0, 0, 0, 0;
     0, 0, 0, 0, 0;
     0, 0, 0, 0, 0]

def outer (u v : Fin 2 → F) : Matrix (Fin 2) (Fin 2) F := fun i j => u i * v j

private theorem first_sq (u : Fin 2 → F) (A : Matrix (Fin 2) (Fin 2) F) :
    firstLift u A * firstLift u A = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [firstLift, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem second_sq (v : Fin 2 → F) (B : Matrix (Fin 2) (Fin 2) F) :
    secondLift v B * secondLift v B = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [secondLift, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem second_first (u v : Fin 2 → F) (A B : Matrix (Fin 2) (Fin 2) F) :
    secondLift v B * firstLift u A = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp
    [firstLift, secondLift, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem first_second (u v : Fin 2 → F) (A B : Matrix (Fin 2) (Fin 2) F) :
    firstLift u A * secondLift v B = corner (outer u v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp
    [firstLift, secondLift, corner, outer, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem square_zero_commutator {R : Type*} [Ring R] (a b : R)
    (haa : a * a = 0) (hbb : b * b = 0) (hba : b * a = 0) :
    (1 + a) * (1 + b) * (1 - a) * (1 - b) = 1 + a * b := by
  have triple_product : (1 + a) * (1 + b) * (1 - a) = 1 + b + a * b := by
    calc
      _ = 1 + b + a * b - a * a - b * a - a * (b * a) := by noncomm_ring
      _ = _ := by simp [haa, hba]
  rw [triple_product]
  calc
    _ = 1 + a * b - b * b - a * (b * b) := by noncomm_ring
    _ = _ := by simp [hbb]

/-- Both lifts have inverses obtained by subtracting their square-zero part.
Their commutator has the stated corner independently of the two direct maps. -/
theorem two_plane_commutator (u v : Fin 2 → F) (A B : Matrix (Fin 2) (Fin 2) F) :
    (1 + firstLift u A) * (1 + secondLift v B) *
      (1 - firstLift u A) * (1 - secondLift v B) = 1 + corner (outer u v) := by
  calc
    _ = 1 + firstLift u A * secondLift v B := square_zero_commutator _ _
      (first_sq u A) (second_sq v B) (second_first u v A B)
    _ = _ := by rw [first_second]

/-- A nonzero outgoing column and incoming row give a nonzero singular
corner, the rank-one possibility excluded by the scalar-shear bound. -/
theorem outer_ne_zero_and_det_zero (u v : Fin 2 → F)
    (hu : u ≠ 0) (hv : v ≠ 0) :
    outer u v ≠ 0 ∧ (outer u v).det = 0 := by
  have nonzero (z : Fin 2 → F) (hz : z ≠ 0) : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  obtain ⟨i, hi⟩ := nonzero u hu
  obtain ⟨j, hj⟩ := nonzero v hv
  constructor
  · intro h
    exact mul_ne_zero hi hj (congrFun (congrFun h i) j)
  · simp [outer, Matrix.det_fin_two]
    ring

#print axioms two_plane_commutator
#print axioms outer_ne_zero_and_det_zero

end Wilde
