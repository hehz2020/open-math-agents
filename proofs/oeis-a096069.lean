import OMAStatements.S_oeis_a096069
import Mathlib.NumberTheory.LSeries.PrimesInAP

-- Apply Dirichlet's theorem to a single reduced residue class modulo M * p.
theorem OMA.solution : type_of% @OMA.S_oeis_a096069.main := by
  intro p hp h2 h5
  let M := 10 ^ (Nat.digits 10 p).length
  have c10 : p.Coprime 10 := by
    change p.Coprime (2 * 5)
    exact ((Nat.coprime_primes hp (by decide)).2 h2).mul_right
      ((Nat.coprime_primes hp (by decide)).2 h5)
  have c : p.Coprime M := c10.pow_right _
  obtain ⟨a, haM, hap⟩ := Nat.chineseRemainder c.symm p 1
  have caM : a.Coprime M := haM.gcd_eq.trans c
  have cap : a.Coprime p := hap.gcd_eq.trans (Nat.gcd_one_left p)
  have hM : M ≠ 0 := pow_ne_zero _ (by decide)
  obtain ⟨q, _, hq, hqa⟩ := Nat.forall_exists_prime_gt_and_modEq p
    (Nat.mul_ne_zero hM hp.ne_zero) (caM.mul_right cap)
  exact ⟨q, hq, (hqa.of_dvd (dvd_mul_right M p)).trans haM,
    (hqa.of_dvd (dvd_mul_left p M)).trans hap⟩
