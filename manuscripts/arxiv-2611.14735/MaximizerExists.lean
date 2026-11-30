import Mathlib

namespace OMA.S_arxiv_2611_14735

open scoped BigOperators

private def countBin {N n : ℕ} (draw : Fin N → Fin n) (i : ℕ) : ℕ :=
  (Finset.univ.filter fun j => (draw j).val = i).card

private def linearStatistic {N n : ℕ} (draw : Fin N → Fin n) : ℕ :=
  ∑ i ∈ Finset.range (n - 1),
    ((countBin draw (i + 1) : ℤ) - (countBin draw i : ℤ)).natAbs

/-- All labelled draws are equally likely, so their count vector
has the uniform multinomial distribution. The statistic uses only
consecutive bin pairs of the open chain. -/
private noncomputable def linearVariance (N n : ℕ) : ℝ :=
  let outcomes := (Finset.univ : Finset (Fin N → Fin n))
  let mean := (∑ draw ∈ outcomes, (linearStatistic draw : ℝ)) / (n : ℝ) ^ N
  (∑ draw ∈ outcomes, ((linearStatistic draw : ℝ) - mean) ^ 2) / (n : ℝ) ^ N

private def isMaximizer (N n : ℕ) : Prop :=
  2 ≤ n ∧ ∀ m : ℕ, 2 ≤ m → linearVariance N m ≤ linearVariance N n


open Finset
private theorem mass {N n : ℕ} (x : Fin N → Fin n) :
    ∑ k ∈ range n, countBin x k = N := by
  classical
  simp only [countBin, card_filter]
  rw [sum_comm]
  simp

private theorem edgeMass (a b : ℕ) :
    ((a : ℤ) - (b : ℤ)).natAbs + 2 * min a b = a+b := by
  rcases le_total b a with h|h
  · rw [← Int.ofNat_sub h, Int.natAbs_natCast, min_eq_right h]
    omega
  · have hh : (a:ℤ)-(b:ℤ) = -(↑(b-a) : ℤ) := by omega
    rw [hh, Int.natAbs_neg, Int.natAbs_natCast, min_eq_left h]
    omega

private theorem totalEdges {N n : ℕ} (x : Fin N → Fin (n+1)) :
    linearStatistic x + 2 * (∑ i ∈ range n, min (countBin x (i+1)) (countBin x i)) +
      countBin x 0 + countBin x n = 2*N := by
  simp only [linearStatistic, Nat.add_sub_cancel]
  rw [mul_sum, ← sum_add_distrib]
  simp_rw [edgeMass]
  rw [sum_add_distrib]
  have h₁ := sum_range_succ' (countBin x) n
  have h₂ := sum_range_succ (countBin x) n
  have h₃ := mass x
  omega

private theorem upperStat {N n : ℕ} (hn : 0 < n) (x : Fin N → Fin n) :
    linearStatistic x ≤ 2*N := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have := totalEdges x
  omega

private theorem binPos {N n : ℕ} (x : Fin N → Fin n) (k : ℕ) :
    0 < countBin x k ↔ ∃ i, (x i).val = k := by
  simp [countBin, Finset.card_pos, Finset.Nonempty]

private theorem goodStat {N n : ℕ} (hn : 0<n) (x : Fin N → Fin n)
    (h₁ : ∀ i, 0<(x i).val ∧ (x i).val+1<n)
    (h₂ : ∀ i j, i≠j → 1<Nat.dist (x i).val (x j).val) :
    linearStatistic x = 2*N := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h₃ := totalEdges x
  have h₄ : countBin x 0 = 0 := by
    by_contra! h
    obtain ⟨i,hi⟩ := (binPos x 0).mp (Nat.pos_of_ne_zero h)
    have := (h₁ i).1; omega
  have h₅ : countBin x k = 0 := by
    by_contra! h
    obtain ⟨i,hi⟩ := (binPos x k).mp (Nat.pos_of_ne_zero h)
    have := (h₁ i).2; omega
  have h₆ : ∀ i, min (countBin x (i+1)) (countBin x i) = 0 := by
    intro i
    by_contra! h
    obtain ⟨j,hj⟩ := (binPos x (i+1)).mp (lt_min_iff.mp (Nat.pos_of_ne_zero h)).1
    obtain ⟨l,hl⟩ := (binPos x i).mp (lt_min_iff.mp (Nat.pos_of_ne_zero h)).2
    have hne : j≠l := by rintro rfl; omega
    have := h₂ j l hne
    simp [Nat.dist, hj, hl] at this
  simp [h₄,h₅,h₆] at h₃
  exact h₃

private theorem mean_min {ι : Type} [Fintype ι] [Nonempty ι] (f : ι→ℝ) (c : ℝ) :
    (∑ x, (f x - (∑ y, f y)/(Fintype.card ι : ℝ))^2) ≤ ∑ x, (f x-c)^2 := by
  classical
  let μ := (∑ y, f y)/(Fintype.card ι : ℝ)
  change (∑ x, (f x-μ)^2) ≤ _
  have hd : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  have hsum : ∑ x, (f x-μ) = 0 := by
    rw [sum_sub_distrib]
    simp [μ, hd, mul_div_cancel₀]
  have hshift (x : ι) : (f x-c)^2 = ((f x-μ)^2 + (μ-c)^2) + 2*(μ-c)*(f x-μ) := by ring
  simp_rw [hshift]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hsum]
  simp only [mul_zero, add_zero, le_add_iff_nonneg_right]
  exact sum_nonneg fun _ _ => sq_nonneg _



def ltsBad {N n : ℕ} (x : Fin N → Fin n) : Prop :=
  (∃ i, (x i).val = 0 ∨ (x i).val + 1 = n) ∨
  (∃ i j, i ≠ j ∧ Nat.dist (x i).val (x j).val ≤ 1)

open Classical in
private theorem ltsFiber {M n d : ℕ} (i : Fin (M+1)) (P : (Fin (M+1) → Fin n) → Prop) [DecidablePred P]
    (code : (Fin (M+1) → Fin n) → Fin d)
    (hu : ∀ x y, P x → P y → code x = code y →
      (∀ j, j ≠ i → x j = y j) → x i = y i) :
    (Finset.univ.filter P).card ≤ d*n^M := by
  let f (x : Fin (M+1) → Fin n) : Fin d × (Fin M → Fin n) :=
    (code x, fun k => x (i.succAbove k))
  have h := Finset.card_le_card_of_injOn (s := Finset.univ.filter P)
    (t := Finset.univ) f (fun _ _ => Finset.mem_univ _) (by
      intro x hx y hy h
      have hrest : ∀ j, j ≠ i → x j = y j := by
        intro j hj
        obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
        exact congrFun (congrArg Prod.snd h) k
      funext j
      by_cases hj : j = i
      · subst j
        exact hu _ _ (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
          (congrArg Prod.fst h) hrest
      · exact hrest j hj)
  simpa using h

open Classical in
theorem ltsBad_card {N n : ℕ} (_hn : 0 < n) :
    (Finset.univ.filter (fun x : Fin N → Fin n => ltsBad x)).card * n ≤
      (2*N + 3*N^2)*n^N := by
  cases N with
  | zero => simp [ltsBad]
  | succ M =>
    let A (i : Fin (M+1)) : Finset (Fin (M+1) → Fin n) :=
      Finset.univ.filter (fun x => (x i).val = 0 ∨ (x i).val + 1 = n)
    let B (p : Fin (M+1) × Fin (M+1)) : Finset (Fin (M+1) → Fin n) :=
      Finset.univ.filter (fun x => p.1 ≠ p.2 ∧ Nat.dist (x p.1).val (x p.2).val ≤ 1)
    have ha (i : Fin (M+1)) : (A i).card ≤ 2*n^M := by
      dsimp only [A]
      apply ltsFiber (n := n) i (fun x => (x i).val = 0 ∨ (x i).val + 1 = n) (fun x => (⟨min 1 (x i).val, by omega⟩ : Fin 2))
      intro x y hx hy he _
      have he' : min 1 (x i).val = min 1 (y i).val := congrArg Fin.val he
      apply Fin.ext
      omega
    have hb (p : Fin (M+1) × Fin (M+1)) : (B p).card ≤ 3*n^M := by
      dsimp only [B]
      apply ltsFiber (n := n) p.1 (fun x => p.1 ≠ p.2 ∧ Nat.dist (x p.1).val (x p.2).val ≤ 1) (fun x => (⟨min 2 ((x p.1).val + 1 - (x p.2).val), by omega⟩ : Fin 3))
      intro x y hx hy he hrest
      obtain ⟨hne,hx⟩ := hx
      obtain ⟨_,hy⟩ := hy
      have hj := congrArg Fin.val (hrest _ hne.symm)
      have he' : min 2 ((x p.1).val + 1 - (x p.2).val) =
        min 2 ((y p.1).val + 1 - (y p.2).val) := congrArg Fin.val he
      apply Fin.ext
      dsimp [Nat.dist] at hx hy
      omega
    have cover : (Finset.univ.filter (fun x : Fin (M+1) → Fin n => ltsBad x)) ⊆
        Finset.univ.biUnion A ∪ Finset.univ.biUnion B := by
      intro x hx
      rcases (Finset.mem_filter.mp hx).2 with ⟨i, hi⟩ | ⟨i,j,hij,h⟩
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨(i,j), Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij,h⟩⟩)
    have h1 := Finset.card_biUnion_le_card_mul Finset.univ A (2*n^M) (fun i _ => ha i)
    have h2 := Finset.card_biUnion_le_card_mul Finset.univ B (3*n^M) (fun p _ => hb p)
    have hc := (Finset.card_le_card cover).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2))
    simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_prod] at hc
    calc
      _ ≤ ((M+1) * (2*n^M) + ((M+1)*(M+1)) * (3*n^M)) * n := Nat.mul_le_mul_right _ hc
      _ = _ := by rw [pow_succ n M]; ring

open Classical in
private theorem var_upper {N n : ℕ} (hn : 0 < n)
    (hcard : (univ.filter (fun x : Fin N → Fin n => ltsBad x)).card * n ≤
      (2*N + 3*N^2) * n^N) :
    linearVariance N n ≤ (2*(N:ℝ))^2 * (2*N + 3*N^2) / n := by
  classical
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hd : 0 < (n:ℝ)^N := pow_pos hn' _
  let F := fun x : Fin N → Fin n => (linearStatistic x : ℝ)
  let s := univ.filter (fun x : Fin N → Fin n => ltsBad x)
  have hm := mean_min F (2*N)
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hm
  have hcmp : (∑ x, (F x - 2*N)^2) ≤ (s.card:ℝ) * (2*N)^2 := by
    calc
      _ ≤ ∑ x, (if ltsBad x then (2*(N:ℝ))^2 else 0) := by
        apply sum_le_sum
        intro x _
        by_cases hb : ltsBad x
        · rw [if_pos hb]
          have hU : F x ≤ 2*(N:ℝ) := by dsimp [F]; exact_mod_cast upperStat hn x
          have hL : 0 ≤ F x := by dsimp [F]; positivity
          nlinarith [mul_nonneg hL (sub_nonneg.mpr hU)]
        · rw [if_neg hb]
          simp only [ltsBad, not_or, not_exists, not_and, not_le] at hb
          have hg := goodStat hn x (fun i => by have h := hb.1 i; have := (x i).isLt; omega) hb.2
          simp [F,hg]
      _ = _ := by simp [s, ← sum_filter]
  have hcard' : (s.card:ℝ)*n ≤ (2*(N:ℝ)+3*N^2)*(n:ℝ)^N := by exact_mod_cast hcard
  unfold linearVariance
  apply (div_le_div_iff₀ hd hn').2
  calc
    _ ≤ ((s.card:ℝ) * (2*N)^2)*n := mul_le_mul_of_nonneg_right (hm.trans hcmp) hn'.le
    _ = (2*(N:ℝ))^2 * ((s.card:ℝ)*n) := by ring
    _ ≤ _ := by simpa only [mul_assoc] using
                        mul_le_mul_of_nonneg_left hcard' (sq_nonneg (2*(N:ℝ)))

open Classical in
private theorem exists_max_of_card (N : ℕ)
    (hcard : ∀ n : ℕ, 0<n → (univ.filter (fun x : Fin N → Fin n => ltsBad x)).card*n ≤
         (2*N+3*N^2)*n^N) : ∃ n, isMaximizer N n := by
  classical
  by_cases hpeak : ∃ k : ℕ, 2≤k ∧ 0<linearVariance N k
  · obtain ⟨k,hk,hpos⟩ := hpeak
    let B := (2*(N:ℝ))^2*(2*N+3*N^2)
    have hlim := tendsto_const_div_atTop_nhds_zero_nat (𝕜:=ℝ) B
    obtain ⟨m,hm⟩ := Filter.eventually_atTop.mp (hlim.eventually_lt_const hpos)
    let s := Finset.Icc 2 (max k m)
    have hks : k∈s := mem_Icc.mpr ⟨hk, le_max_left ..⟩
    obtain ⟨j,hj,hjmax⟩ := s.exists_max_image (linearVariance N) ⟨k,hks⟩
    refine ⟨j, (mem_Icc.mp hj).1, ?_⟩
    intro l hl
    by_cases hle : l ≤ max k m
    · exact hjmax l (mem_Icc.mpr ⟨hl,hle⟩)
    · exact (var_upper (by omega) (hcard l (by omega))).trans ((hm l (by omega)).le.trans (hjmax k hks))
  · refine ⟨2,by decide,?_⟩
    intro m hm
    have h₂ : 0 ≤ linearVariance N 2 := by unfold linearVariance; positivity
    exact (not_lt.mp fun hp => hpeak ⟨m,hm,hp⟩).trans h₂

theorem maximizer_exists (N : ℕ) : ∃ n, isMaximizer N n :=
  exists_max_of_card N (fun _ hn => ltsBad_card hn)

#print axioms maximizer_exists
end OMA.S_arxiv_2611_14735
