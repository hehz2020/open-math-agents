import OMAStatements.S_mo_450392

open OMA.S_mo_450392

private theorem sum_indices (n : ℕ) :
    ∑ h ∈ Finset.range (2*n+2), (h : ℝ) = (n+1 : ℝ) * (2*n+1) := by
  induction n with
  | zero => norm_num [Finset.sum_range_succ]
  | succ n ih =>
    rw [show 2*(n+1)+2 = (2*n+2)+1+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    push_cast
    ring

theorem OMA.solution : type_of% @OMA.S_mo_450392.main := by
  intro n _
  let t (h : ℕ) := Real.sqrt ((n : ℝ)^2 + h)
  let L (h : ℕ) := (2*(n:ℝ)+1)*n+h
  have bounds (h : ℕ) (hh : h ∈ Finset.range (2*n+2)) :
      L h ≤ (2*(n:ℝ)+1)*t h ∧ (2*(n:ℝ)+1)*t h ≤ L h + 1/4 := by
    have hh' : h ≤ 2*n+1 := by have := Finset.mem_range.mp hh; omega
    have hr : (h : ℝ) ≤ 2*(n:ℝ)+1 := by exact_mod_cast hh'
    have ht : t h ^ 2 = (n : ℝ)^2+h := Real.sq_sqrt (by positivity)
    have hlo : (n:ℝ) ≤ t h :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (Nat.cast_nonneg h))
    have hhi : t h ≤ (n:ℝ)+1 := (Real.sqrt_le_left (by positivity)).2 (by nlinarith)
    dsimp only [L]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]
    · nlinarith [sq_nonneg (t h - (n+1/2 : ℝ))]
  have hL : ∑ h ∈ Finset.range (2*n+2), L h =
      (2*(n:ℝ)+1)*((n+1)*(2*n+1)) := by
    simp only [L, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, sum_indices]
    push_cast
    ring
  have hlo := Finset.sum_le_sum fun h hh => (bounds h hh).1
  have hhi := Finset.sum_le_sum fun h hh => (bounds h hh).2
  rw [hL, ← Finset.mul_sum] at hlo
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hL, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at hhi
  push_cast at hhi
  have hhex : (hexagonal (n+1) : ℝ) = ((n:ℝ)+1)*(2*n+1) := by
    unfold hexagonal
    rw [show 2*(n+1)-1 = 2*n+1 by omega]
    push_cast
    ring
  apply (Nat.floor_eq_iff (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)).2
  rw [hhex]
  constructor
  · exact (mul_le_mul_iff_right₀ (by positivity : 0 < 2*(n:ℝ)+1)).mp hlo
  · apply (mul_lt_mul_iff_right₀ (by positivity : 0 < 2*(n:ℝ)+1)).mp
    change (2*(n:ℝ)+1)*(∑ h ∈ Finset.range (2*n+2), t h) < _
    linarith [show 0 ≤ (n : ℝ) by positivity]
