import OMAStatements.S_oeis_a248183
import Mathlib.Tactic

open OMA.S_oeis_a248183

private theorem tail_value (k : ℕ) :
    tail k = 1 / (2 * ((k : ℚ) + 1) * (k + 2)) := by
  induction k with
  | zero => norm_num [tail]
  | succ k ih =>
    have h : tail (k + 1) = tail k - 1 / (((k : ℚ) + 1) * (k+2) * (k+3)) := by
      simp [tail, Finset.sum_range_succ, sub_sub]
    rw [h, ih, Nat.cast_add, Nat.cast_one]
    field_simp <;> ring

private theorem tail_lt_iff (n k : ℕ) (hn : 0 < n) :
    tail k < 1 / (n : ℚ)^2 ↔ n^2 < 2*(k+1)*(k+2) := by
  rw [tail_value, div_lt_div_iff₀ (by positivity) (by positivity)]
  simp only [one_mul]
  exact_mod_cast Iff.rfl

-- A square is never one less than twice a product of consecutive integers.
private theorem gap (n k : ℕ) (h : n^2 < 2*(k+1)*(k+2)) :
    n^2 + 2 ≤ 2*(k+1)*(k+2) := by
  by_contra! hsmall
  have he : 2*(k+1)*(k+2) = n^2 + 1 := by omega
  obtain ⟨u, hu | hu⟩ := Nat.even_or_odd' n <;>
    obtain ⟨v, hv | hv⟩ := Nat.even_or_odd' k <;>
    rw [hu, hv] at he <;> ring_nf at he <;> omega

private theorem cutoff (n k : ℕ) : proposal n ≤ k ↔ n^2 < 2*(k+1)*(k+2) := by
  have hroot : proposal n ≤ k ↔ (2*n^2+4).sqrt < 2*k+3 := by
    unfold proposal
    omega
  rw [hroot, Nat.sqrt_lt']
  constructor
  · intro h
    nlinarith
  · intro h
    have g := gap n k h
    nlinarith

theorem OMA.solution : type_of% @OMA.S_oeis_a248183.main := by
  intro n hn
  have hn0 : 0 < n := by omega
  have hs : 3 ≤ (2*n^2+4).sqrt := Nat.le_sqrt'.2 (by nlinarith)
  refine ⟨⟨?_, (tail_lt_iff n _ hn0).2 ((cutoff n _).1 le_rfl)⟩, ?_⟩
  · unfold proposal
    omega
  · intro k hk
    exact (cutoff n k).2 ((tail_lt_iff n k hn0).1 hk.2)
