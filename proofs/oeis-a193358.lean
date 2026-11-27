import OMAStatements.S_oeis_a193358
import Mathlib.Tactic

open OMA.S_oeis_a193358

-- Chai Wah Wu's block description on OEIS A193358: block r begins at r(r+1).
-- Its entries are 2r+2, except for the penultimate entry, which is 2r+1.
private def start (r : ℕ) := r*(r+1)
private theorem next_start (r : ℕ) : start (r+1) = start r + 2*r+2 := by unfold start; ring
private theorem start_mono : Monotone start := by
  intro a b h
  exact Nat.mul_le_mul h (by omega)
private theorem bound_exists (n : ℕ) : ∃ r : ℕ, n < start (r+1) :=
  ⟨n, by rw [next_start]; omega⟩
private noncomputable def row (n : ℕ) := Nat.find (bound_exists n)
private theorem row_at (r s : ℕ) (hs : s < 2*r+2) : row (start r+s) = r := by
  have ub : row (start r+s) ≤ r := Nat.find_min' _ (by rw [next_start]; omega)
  have spec : start r+s < start (row (start r+s)+1) := Nat.find_spec (bound_exists (start r+s))
  exact le_antisymm ub (by by_contra! h; have := start_mono (show row (start r+s)+1 ≤ r by omega); omega)
private theorem coords (n : ℕ) : ∃ r s, s < 2*r+2 ∧ n = start r + s := by
  induction n with
  | zero => exact ⟨0,0,by decide,rfl⟩
  | succ n ih =>
    obtain ⟨r,s,hs,rfl⟩ := ih
    by_cases h : s+1 < 2*r+2
    · exact ⟨r,s+1,h,by omega⟩
    · exact ⟨r+1,0,by omega,by rw [next_start]; omega⟩

private noncomputable def term (n : ℕ) : ℕ :=
  if n = start (row n) + 2*row n then 2*row n+1 else 2*row n+2
private theorem at_pos (r s : ℕ) (hs : s < 2*r+2) :
    term (start r + s) = if s = 2*r then 2*r+1 else 2*r+2 := by
  simp [term, row_at r s hs]
private theorem term_pos (n : ℕ) : 0 < term n := by unfold term; split <;> omega

private theorem term_rec (n : ℕ) (hn : 2 ≤ n) : term n = term (n-term (n-2)) + 2 := by
  obtain ⟨r,s,hs,rfl⟩ := coords n
  cases r with
  | zero => norm_num [start] at hn hs; omega
  | succ r =>
    by_cases h0 : s = 0
    · subst s
      have e : start (r+1)+0-2 = start r + 2*r := by rw [next_start]; omega
      rw [e, at_pos r (2*r) (by omega), if_pos rfl]
      have e' : start (r+1)+0-(2*r+1) = start r+1 := by rw [next_start]; omega
      rw [e', at_pos (r+1) 0 (by omega), at_pos r 1 (by omega), if_neg (by omega), if_neg (by omega)]
      omega
    · by_cases h1 : s = 1
      · subst s
        have e : start (r+1)+1-2 = start r+(2*r+1) := by rw [next_start]; omega
        rw [e, at_pos r (2*r+1) (by omega), if_neg (by omega)]
        have e' : start (r+1)+1-(2*r+2) = start r+1 := by rw [next_start]; omega
        rw [e', at_pos (r+1) 1 (by omega), at_pos r 1 (by omega), if_neg (by omega), if_neg (by omega)]
        omega
      · have e : start (r+1)+s-2 = start (r+1)+(s-2) := by omega
        rw [e, at_pos (r+1) (s-2) (by omega), if_neg (by omega)]
        have e' : start (r+1)+s-(2*(r+1)+2) = start r+(s-2) := by rw [next_start]; omega
        rw [e', at_pos _ _ hs, at_pos r (s-2) (by omega)]
        split <;> split <;> omega

private theorem implements : IsA193358 term := by
  refine ⟨?_, ?_, term_rec⟩
  · exact (at_pos 0 0 (by decide)).trans (by decide)
  · exact (at_pos 0 1 (by decide)).trans (by decide)

private theorem uniqueness {f : ℕ → ℕ} (hf : IsA193358 f) (n : ℕ) : f n = term n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 2
    · interval_cases n <;> first | exact hf.1.trans implements.1.symm | exact hf.2.1.trans implements.2.1.symm
    · rw [hf.2.2 n (by omega), term_rec n (by omega), ih (n-2) (by omega)]
      rw [ih _ (Nat.sub_lt (by omega) (term_pos _))]

theorem OMA.solution : type_of% @OMA.S_oeis_a193358.main := by
  refine ⟨⟨term, implements⟩, ?_⟩
  intro f hf
  have ef : f = term := funext (uniqueness hf)
  subst f
  constructor
  · intro k hk
    obtain ⟨u, hu | hu⟩ := Nat.even_or_odd' k
    · cases u with
      | zero => omega
      | succ u =>
        refine ⟨start u+(2*u+1), ?_⟩
        rw [at_pos u (2*u+1) (by omega), if_neg (by omega)]
        omega
    · exact ⟨start u+2*u, by rw [at_pos u (2*u) (by omega), if_pos rfl, hu]⟩
  · intro m n h ho
    obtain ⟨r,s,hs,rfl⟩ := coords m
    obtain ⟨t,u,hu,rfl⟩ := coords n
    rw [at_pos r s hs] at h ho
    rw [at_pos t u hu] at h
    by_cases es : s = 2*r
    · rw [if_pos es] at h
      by_cases eu : u = 2*t
      · rw [if_pos eu] at h
        have e : r = t := by omega
        subst t
        omega
      · rw [if_neg eu] at h
        omega
    · rw [if_neg es] at ho
      omega
