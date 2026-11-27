import OMAStatements.S_oeis_a105595

open OMA.S_oeis_a105595

private theorem row_sum (j n : ℕ) (hj : j ≤ n) :
    (∑ k ∈ Finset.range (n + 1), (j.choose k : ZMod 2)) = (2 : ZMod 2) ^ j := by
  have e : (∑ k ∈ Finset.range (n + 1), j.choose k) = 2 ^ j := by
    rw [← Nat.sum_range_choose j]
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro k _ hk
    apply Nat.choose_eq_zero_of_lt
    have : ¬ k < j + 1 := by simpa only [Finset.mem_range] using hk
    omega
  simpa using congrArg (fun t : ℕ => (t : ZMod 2)) e

-- Bing Gao's argument on OEIS A105595: after summing first along binomial rows,
-- each positive row index contributes a multiple of two.
theorem OMA.solution : type_of% @OMA.S_oeis_a105595.main := by
  intro n
  apply ZMod.intCast_eq_one_iff_odd.mp
  have rem (z : ℤ) : ((z % 2 : ℤ) : ZMod 2) = (z : ZMod 2) := ZMod.intCast_mod z 2
  simp only [a, T, Int.cast_sum, rem, Int.cast_mul, Int.cast_natCast]
  rw [Finset.sum_comm]
  calc
    _ = ∑ j ∈ Finset.range (n + 1),
        (↑|ArithmeticFunction.moebius (n.choose j)| : ZMod 2) * (2 : ZMod 2) ^ j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [← Finset.mul_sum, row_sum j n (by simpa using hj)]
    _ = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj
        simp [show (2 : ZMod 2) = 0 by decide, hj]
      · simp
