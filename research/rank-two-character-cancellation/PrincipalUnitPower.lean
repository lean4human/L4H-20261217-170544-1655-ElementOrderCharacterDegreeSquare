import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic

namespace WildeRankTwo

open scoped BigOperators

private theorem nilpotent_step {R : Type*} [CommRing R] {p j : ℕ}
    (prime : p.Prime) (pThree : 3 ≤ p) (positive : 0 < j)
    (x err : R) (zero : (p : R) ^ (j + 2) = 0) :
    (1 + (p : R) ^ j * x + (p : R) ^ (j + 1) * err) ^ p =
      1 + (p : R) ^ (j + 1) * x := by
  let X := x + (p : R) * err
  have expand : 1 + (p : R) ^ j * x + (p : R) ^ (j + 1) * err =
      (p : R) ^ j * X + 1 := by
    simp only [X, pow_succ]
    ring
  have vanish (k : ℕ) (h : j+2 ≤ k) : (p : R) ^ k = 0 := pow_eq_zero_of_le h zero
  rw [expand, add_pow]
  simp only [one_pow, mul_one]
  have cut : ({0, 1} : Finset ℕ) ⊆ Finset.range (p+1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have reduces : ∑ k ∈ ({0, 1} : Finset ℕ), ((p : R)^j * X)^k * (p.choose k : R) =
      ∑ k ∈ Finset.range (p+1), ((p : R)^j * X)^k * (p.choose k : R) := by
    apply Finset.sum_subset cut
    intro k kp notSmall
    have le : k ≤ p := by have := Finset.mem_range.mp kp; omega
    have big : 2 ≤ k := by
      have n0 : k ≠ 0 := fun h => notSmall (by simp [h])
      have n1 : k ≠ 1 := fun h => notSmall (by simp [h])
      omega
    by_cases eq : k = p
    · subst k
      simp only [Nat.choose_self, Nat.cast_one, mul_one, mul_pow, ← pow_mul]
      rw [vanish _ (by nlinarith), zero_mul]
    · obtain ⟨c, hc⟩ := prime.dvd_choose_self (by omega : k ≠ 0) (by omega : k < p)
      rw [hc, Nat.cast_mul, mul_pow, ← pow_mul]
      have zero' : (p : R) ^ (j*k+1) = 0 := vanish _ (by nlinarith)
      calc
        _ = (p : R) ^ (j*k+1) * (X^k * (c : R)) := by rw [pow_succ]; ring
        _ = _ := by rw [zero', zero_mul]
  rw [← reduces, Finset.sum_insert (by decide : 0 ∉ ({1} : Finset ℕ)), Finset.sum_singleton]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_one, Nat.choose_one_right]
  simp only [X, add_mul, mul_add]
  calc
    _ = 1 + (p : R)^(j+1)*x + (p : R)^(j+2)*err := by
      simp only [show j+2 = (j+1)+1 by omega, pow_succ]
      ring
    _ = _ := by rw [zero, zero_mul, add_zero]

theorem principal_unit_congruence {R : Type*} [CommRing R] {p j : ℕ}
    (prime : p.Prime) (pThree : 3 ≤ p) (positive : 0 < j) (x err : R) :
    ∃ correction : R,
      (1 + (p : R)^j * x + (p : R)^(j+1) * err)^p =
        1 + (p : R)^(j+1)*x + (p : R)^(j+2)*correction := by
  let I : Ideal R := Ideal.span {(p : R) ^ (j+2)}
  let q : R →+* R ⧸ I := Ideal.Quotient.mk I
  have zero : (p : R ⧸ I) ^ (j+2) = 0 := by
    have mem : (p : R) ^ (j+2) ∈ I := Ideal.mem_span_singleton_self _
    simpa only [q, map_pow, map_natCast] using Ideal.Quotient.eq_zero_iff_mem.mpr mem
  have eq := nilpotent_step prime pThree positive (q x) (q err) zero
  let lhs := (1 + (p : R)^j * x + (p : R)^(j+1) * err)^p
  let rhs := 1 + (p : R)^(j+1)*x
  have eql : q lhs = q rhs := by
    simpa only [lhs, rhs, map_pow, map_add, map_mul, map_one, map_natCast] using eq
  have mem : lhs - rhs ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp
    (show q (lhs - rhs) = 0 by rw [map_sub, eql, sub_self])
  obtain ⟨correction, hc⟩ := Ideal.mem_span_singleton.mp mem
  refine ⟨correction, ?_⟩
  change lhs = rhs + (p : R) ^ (j+2) * correction
  rw [← hc]
  ring

theorem principal_unit_power {R : Type*} [CommRing R] {p : ℕ}
    (prime : p.Prime) (pThree : 3 ≤ p) (x : R) (n : ℕ) :
    ∃ correction : R, (1 + (p : R)*x)^(p^n) =
      1 + (p : R)^(n+1)*x + (p : R)^(n+2)*correction := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨err, herr⟩ := ih
    rw [pow_succ p n, pow_mul, herr]
    exact principal_unit_congruence prime pThree (by omega : 0 < n+1) x err

end WildeRankTwo

#print axioms WildeRankTwo.principal_unit_power
