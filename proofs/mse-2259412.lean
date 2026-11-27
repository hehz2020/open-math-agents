import OMAStatements.S_mse_2259412

open OMA.S_mse_2259412

private theorem step (n : ℕ) : a (n+1) = a n + (n+1).factorial :=
  Finset.sum_Icc_succ_top (by omega) _

private theorem pos_a {n : ℕ} (hn : 0 < n) : 0 < a n := by
  cases n with
  | zero => omega
  | succ k =>
    rw [step]
    have := Nat.factorial_pos (k+1)
    omega

private theorem greater {n : ℕ} (hn : 2 ≤ n) : n.factorial < a n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [step]
  exact lt_add_of_pos_left _ (pos_a (by omega : 0 < m))

private theorem eventually_le (p : ℕ) (hp : p.Prime) :
    ∃ K, ∀ n ≥ K, p ∣ n+2 → (a n).factorization p ≤ n.factorial.factorization p := by
  by_cases bad : ∃ k, p ∣ k+2 ∧ k.factorial.factorization p < (a k).factorization p
  · obtain ⟨k, hk, hex⟩ := bad
    have hpos : 0 < k := by
      by_contra! hz
      have : k = 0 := by omega
      subst k
      simp [a] at hex
    have hnext : ¬p ∣ k+1 := by
      intro h
      exact hp.not_dvd_one ((Nat.dvd_add_right h).mp hk)
    let e := k.factorial.factorization p
    have hsmall : (k+1).factorial.factorization p = e := by
      rw [Nat.factorial_succ, Nat.factorization_mul (by omega) (Nat.factorial_pos _).ne']
      simp [e, Nat.factorization_eq_zero_of_not_dvd hnext]
    have hbig : p^(e+1) ∣ a k :=
      (hp.pow_dvd_iff_le_factorization (pos_a hpos).ne').2 hex
    have hmiss : ¬ p^(e+1) ∣ a (k+1) := by
      rw [step, Nat.dvd_add_right hbig, hp.pow_dvd_iff_le_factorization (Nat.factorial_pos _).ne',
        hsmall]
      omega
    have hb : p^(e+1) ∣ (k+2).factorial := by
      rw [Nat.factorial_succ, pow_succ, Nat.mul_comm (p^e)]
      exact Nat.mul_dvd_mul hk ((hp.pow_dvd_iff_le_factorization (Nat.factorial_pos _).ne').2 hsmall.ge)
    have keeps (n : ℕ) (hn : k+1 ≤ n) : ¬p^(e+1) ∣ a n := by
      induction n, hn using Nat.le_induction with
      | base => exact hmiss
      | succ n hn ih =>
        rw [step, Nat.dvd_add_left (hb.trans (Nat.factorial_dvd_factorial (by omega)))]
        exact ih
    refine ⟨k+1, fun n hn _ => ?_⟩
    have hm := keeps n hn
    rw [hp.pow_dvd_iff_le_factorization (pos_a (by omega)).ne'] at hm
    have he : e ≤ n.factorial.factorization p :=
      (Nat.factorization_le_iff_dvd (Nat.factorial_pos _).ne' (Nat.factorial_pos _).ne').2
        (Nat.factorial_dvd_factorial (by omega : k ≤ n)) p
    omega
  · exact ⟨0, fun n _ hd => le_of_not_gt fun h => bad ⟨n, hd, h⟩⟩

theorem OMA.solution : type_of% @OMA.S_mse_2259412.main := by
  classical
  intro hf
  let s := hf.toFinset
  let cutoff (p : ℕ) := if hp : p.Prime then (eventually_le p hp).choose else 0
  let B := s.sup id + s.sup cutoff + 5
  let n := B.factorial - 2
  have hB : B ≤ B.factorial := Nat.self_le_factorial _
  have hB' : 5 ≤ B := by dsimp [B]; omega
  have hn : 2 ≤ n := by dsimp [n]; omega
  have hfac : n + 2 = B.factorial := by dsimp [n]; omega
  have hdiv : a n ∣ n.factorial := by
    apply (Nat.factorization_prime_le_iff_dvd (pos_a (by omega)).ne' (Nat.factorial_pos _).ne').1
    intro p hp
    by_cases hd : p ∣ a n
    · have hs : p ∈ s := hf.mem_toFinset.mpr ⟨hp, n, by omega, hd⟩
      have h1 : p ≤ s.sup id := Finset.le_sup (f := id) hs
      have h2 : cutoff p ≤ s.sup cutoff := Finset.le_sup (f := cutoff) hs
      have h3 : p ∣ n+2 := by
        rw [hfac]
        exact Nat.dvd_factorial hp.pos (by dsimp [B]; omega)
      have hk : cutoff p ≤ n := by dsimp [n, B] at hB ⊢; omega
      rw [show cutoff p = (eventually_le p hp).choose by simp [cutoff, hp]] at hk
      exact (eventually_le p hp).choose_spec n hk h3
    · simp [Nat.factorization_eq_zero_of_not_dvd hd]
  exact (not_lt_of_ge (Nat.le_of_dvd (Nat.factorial_pos n) hdiv)) (greater hn)
