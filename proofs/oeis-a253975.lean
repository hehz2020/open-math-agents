import OMAStatements.S_oeis_a253975
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_oeis_a253975

private theorem add_one_product (x y : ℕ) :
    (x * y + x + y) + 1 = (x + 1) * (y + 1) := by ring

private theorem pow_pred (t : ℕ) : 3 ^ t - 1 + 1 = 3 ^ t := by
  have : 0 < 3 ^ t := by positivity
  omega

-- Write k + 1 = 3^(2n). The smaller factor is 3^t for exactly one t in [1,n].
private def pairFor (n : ℕ) (i : Fin n) : Representations (3 ^ (2*n) - 1) := by
  let t := i.val + 1
  let s := 2*n - t
  have ht : 1 ≤ t := by dsimp [t]; omega
  have hts : t ≤ s := by dsimp [t, s]; omega
  have he : s + t = 2*n := by dsimp [s, t]; omega
  have ht3 : 3 ≤ 3 ^ t := calc
    3 = 3 ^ 1 := by decide
    _ ≤ _ := Nat.pow_le_pow_right (by decide) ht
  refine ⟨(3 ^ s - 1, 3 ^ t - 1), ?_, ?_, ?_⟩
  · dsimp; omega
  · exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hts) 1
  · change (3 ^ s - 1) * (3 ^ t - 1) + (3 ^ s - 1) + (3 ^ t - 1) = _
    apply Nat.succ.inj
    change _ + 1 = _ + 1
    rw [add_one_product, pow_pred, pow_pred, pow_pred, ← pow_add, he]

theorem OMA.solution : type_of% @OMA.S_oeis_a253975.main := by
  intro n _
  refine ⟨3 ^ (2*n) - 1, ⟨Equiv.ofBijective (pairFor n) ⟨?_, ?_⟩⟩⟩
  · intro i j hij
    have h := congrArg (fun p : Representations (3 ^ (2*n) - 1) => p.val.2 + 1) hij
    change 3 ^ (i.val + 1) - 1 + 1 = 3 ^ (j.val + 1) - 1 + 1 at h
    simp only [pow_pred] at h
    have := Nat.pow_right_injective (by decide : 2 ≤ 3) h
    apply Fin.ext
    omega
  · rintro ⟨⟨x,y⟩, hy, hyx, hxy⟩
    change 1 < y at hy
    change y ≤ x at hyx
    change x*y + x + y = 3 ^ (2*n) - 1 at hxy
    have hprod : (x+1)*(y+1) = 3 ^ (2*n) := by
      rw [← add_one_product, hxy, pow_pred]
    have dx : x+1 ∣ 3 ^ (2*n) := ⟨y+1, hprod.symm⟩
    have dy : y+1 ∣ 3 ^ (2*n) := ⟨x+1, by simpa [Nat.mul_comm] using hprod.symm⟩
    obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp dx
    obtain ⟨t, _, ht⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp dy
    rw [hs, ht, ← pow_add] at hprod
    have hsum := Nat.pow_right_injective (by decide : 2 ≤ 3) hprod
    have hts : t ≤ s := by
      by_contra! nope
      have : 3 ^ s < 3 ^ t := Nat.pow_lt_pow_right (by decide) nope
      omega
    have htpos : t ≠ 0 := by rintro rfl; simp at ht; omega
    let i : Fin n := ⟨t - 1, by omega⟩
    have he : i.val + 1 = t := by dsimp [i]; omega
    refine ⟨i, Subtype.ext ?_⟩
    change (3 ^ (2*n - (i.val+1)) - 1, 3 ^ (i.val+1) - 1) = (x,y)
    rw [he, show 2*n-t = s by omega]
    apply Prod.ext <;> dsimp <;> omega
