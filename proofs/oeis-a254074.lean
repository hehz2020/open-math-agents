import OMAStatements.S_oeis_a254074

open OMA.S_oeis_a254074

private theorem units_digit {n : ℕ} (hn : n ≠ 0) : n % 10 ∈ Nat.digits 10 n := by
  rw [Nat.digits_eq_cons_digits_div (by decide) hn]
  exact List.mem_cons_self

-- A multiple of five that has no zero digit ends in 5, so its square ends in 25.
theorem OMA.solution : type_of% @OMA.S_oeis_a254074.main := by
  intro n hn hd
  have hpos : n ≠ 0 := by
    rintro rfl
    simpa using hn.1.1
  have hlast := (hn.1.2.2 _ (units_digit hpos)).1
  have hn5 : n = 10 * (n / 10) + 5 := by omega
  have hs : n ^ 2 = 100 * ((n / 10) ^ 2 + n / 10) + 25 := by
    calc n ^ 2 = (10 * (n / 10) + 5) ^ 2 := congrArg (fun t : ℕ => t ^ 2) hn5
         _ = _ := by ring
  have h2 : 2 ∈ Nat.digits 10 (n ^ 2) := by
    rw [Nat.digits_eq_cons_digits_div (by decide) (by omega : n ^ 2 ≠ 0)]
    apply List.mem_cons_of_mem
    have hmem := units_digit (n := n ^ 2 / 10) (by omega)
    rwa [show n ^ 2 / 10 % 10 = 2 by omega] at hmem
  have := (hn.2.2.2 2 h2).1
  omega
