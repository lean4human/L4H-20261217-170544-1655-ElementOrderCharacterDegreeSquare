import Mathlib.Algebra.Group.AddChar
import Mathlib.Tactic

open scoped BigOperators

theorem translated_character_sum_zero
    {A B R : Type*} [AddGroup A] [AddGroup B] [Fintype B]
    [CommSemiring R] [IsDomain R] [CharZero R]
    (character : AddChar A R) (includeLayer : B →+ A) (x : A)
    (h : ∃ z : B, character (includeLayer z) ≠ 1) :
    ∑ z : B, character (x + includeLayer z) = 0 := by
  classical
  let restricted := character.compAddMonoidHom includeLayer
  have nontrivial : restricted ≠ 0 := by
    obtain ⟨z, hz⟩ := h
    intro equal
    apply hz
    have evaluation := DFunLike.congr_fun equal z
    simpa [restricted] using evaluation
  have vanishes : ∑ z : B, restricted z = 0 :=
    AddChar.sum_eq_zero_iff_ne_zero.mpr nontrivial
  simp only [AddChar.map_add_eq_mul, ← Finset.mul_sum]
  change character x * (∑ z : B, restricted z) = 0
  rw [vanishes, mul_zero]

theorem rank_two_index_exponent {r s a e : ℕ}
    (positive : 0 < r + s) (total : a ≤ r + s - 1) (violation : r + s < e + a) :
    2 ≤ e ∧ r + s - 1 - a ≤ e - 2 := by
  omega

#print axioms translated_character_sum_zero
#print axioms rank_two_index_exponent
