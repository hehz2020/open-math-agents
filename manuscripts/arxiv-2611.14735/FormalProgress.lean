import OMAStatements.S_arxiv_2611_14735
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.GRewrite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FinCases
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

/-! Checked intermediate results for multinomial total variation. The final theorem below is conditional. -/

/-! ## ExistenceBridge -/

namespace BanicLocalization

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
  by_cases hpeak : ∃ k : ℕ, 2 ≤ k ∧ 0<linearVariance N k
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


private abbrev recoverMaximumPredicate {P : ℕ → ℕ → Prop} {Q : ℝ → ℝ → ℕ → Prop}
    (_ : (type_of% @OMA.S_arxiv_2611_14735.main) =
       (∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∃ k : ℕ, 0 < k ∧ ∀ N : ℕ, k ≤ N →
           (∃ n : ℕ, P N n) ∧ Q a b N)) := P

abbrev originalIsMaximizer : ℕ → ℕ → Prop := recoverMaximumPredicate rfl

theorem original_maximizer_exists (N : ℕ) : ∃ n : ℕ, originalIsMaximizer N n :=
  maximizer_exists N

#print axioms original_maximizer_exists

theorem finish_with_localization
    (h : ∃ lower upper : ℝ, 0 < lower ∧ lower ≤ upper ∧
      ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        ∀ n : ℕ, isMaximizer N n →
          lower * Real.sqrt (N : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ upper * Real.sqrt (N : ℝ)) :
    type_of% @OMA.S_arxiv_2611_14735.main := by
  obtain ⟨a,b,ha,hab,N₀,hN₀,h⟩ := h
  exact ⟨a,b,ha,hab,N₀,hN₀,fun N hN => ⟨maximizer_exists N, h N hN⟩⟩

#print axioms finish_with_localization
end BanicLocalization

/-! ## OfficialEdges -/

namespace BanicEdges
open Finset
open scoped BigOperators
noncomputable section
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


private def avg {α : Type} [Fintype α] (f : α→ℝ) : ℝ := (∑ x, f x) / Fintype.card α
private def cov {α : Type} [Fintype α] (f g : α→ℝ) : ℝ :=
  avg (fun x => (f x-avg f)*(g x-avg g))

private def binEdge (N n a b : ℕ) (x : Fin N→Fin n) : ℝ :=
  (((countBin x b : ℤ)-(countBin x a : ℤ)).natAbs : ℝ)

def pathCov (N n i j : ℕ) : ℝ :=
  cov (binEdge N n i (i+1)) (binEdge N n j (j+1))

private theorem avg_sum {ι α : Type} [Fintype α] (s : Finset ι) (f : ι→α→ℝ) :
    avg (fun x => ∑ i∈s, f i x) = ∑ i∈s, avg (f i) := by
  unfold avg
  rw [sum_comm]
  simp only [div_eq_mul_inv, sum_mul]

private theorem cov_sum {ι α : Type} [Fintype α] (s : Finset ι) (f : ι→α→ℝ) :
  cov (fun x => ∑ i∈s, f i x) (fun x => ∑ i∈s, f i x) =
    ∑ i∈s, ∑ j∈s, cov (f i) (f j) := by
  unfold cov
  rw [avg_sum]
  simp_rw [← sum_sub_distrib]
  simp_rw [sum_mul, mul_sum]
  rw [avg_sum]
  exact sum_congr rfl fun i _ => avg_sum _ _

theorem var_double (N n : ℕ) :
    linearVariance N n = ∑ i∈range (n-1), ∑ j∈range (n-1), pathCov N n i j := by
  unfold pathCov
  rw [←cov_sum]
  simp only [linearVariance, linearStatistic, binEdge, cov, avg, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_sum, sq]

private theorem avg_map {α : Type} [Fintype α] (e : α ≃ α) (f : α → ℝ) :
    avg (fun x => f (e x)) = avg f := by
  unfold avg
  rw [e.sum_comp]

private theorem cov_map {α : Type} [Fintype α] (e : α ≃ α) (f g : α→ℝ) :
    cov (fun x => f (e x)) (fun x => g (e x)) = cov f g := by
  simp only [cov,avg_map e]
  exact avg_map e (fun y => (f y-avg f)*(g y-avg g))

private theorem perm_count {N n : ℕ} (σ : Equiv.Perm (Fin n)) (a : Fin n)
    (x : Fin N→Fin n) : countBin (fun j => σ (x j)) (σ a).val = countBin x a.val := by
  unfold countBin
  simp [Fin.ext_iff.symm]

private theorem cov_perm {N n : ℕ} (σ : Equiv.Perm (Fin n)) (a b c d : Fin n) :
    cov (binEdge N n (σ a).val (σ b).val) (binEdge N n (σ c).val (σ d).val) =
      cov (binEdge N n a.val b.val) (binEdge N n c.val d.val) := by
  let e := (Equiv.refl (Fin N)).arrowCongr σ
  have transEdge (u v : Fin n) :
      (fun x => binEdge N n (σ u).val (σ v).val (e x)) = binEdge N n u.val v.val := by
    funext x
    have hx : e x = fun j => σ (x j) := rfl
    simp only [hx, binEdge, perm_count]
  have h := cov_map e (binEdge N n (σ a).val (σ b).val) (binEdge N n (σ c).val (σ d).val)
  rw [transEdge,transEdge] at h
  exact h.symm

private theorem cov_commut (N n i j : ℕ) : pathCov N n i j = pathCov N n j i := by
  unfold pathCov cov
  simp_rw [mul_comm]

private theorem realize {k n : ℕ} (hk : k ≤ n) (v : Fin k→Fin n) (hv : Function.Injective v) :
    ∃ σ : Equiv.Perm (Fin n), ∀ a : Fin k, σ (a.castLE hk) = v a :=
  Equiv.Perm.exists_extending_pair (fun a : Fin k => a.castLE hk) v
    (by intro a b h; exact Fin.ext (congrArg (fun z : Fin n => z.val) h)) hv

private theorem eq_diag {N n i : ℕ} (hi : i<n-1) :
    pathCov N n i i = pathCov N n 0 0 := by
  have hn : 2 ≤ n := by omega
  let v0 : Fin n := ⟨i,by omega⟩
  let v1 : Fin n := ⟨i+1,by omega⟩
  let a0 : Fin 2 := 0
  let a1 : Fin 2 := 1
  let v : Fin 2→Fin n := ![v0,v1]
  have hinj : Function.Injective v := by
    intro a b h
    have h' := congrArg Fin.val h
    fin_cases a <;> fin_cases b <;> first | rfl | (simp [v,v0,v1] at h')
  obtain ⟨σ,hσ⟩ := realize hn v hinj
  have h0 : σ (a0.castLE hn) = v0 := hσ a0
  have h1 : σ (a1.castLE hn) = v1 := hσ a1
  have eq := cov_perm (N:=N) σ (a0.castLE hn) (a1.castLE hn) (a0.castLE hn) (a1.castLE hn)
  rw [h0, h1] at eq
  exact eq

private theorem eq_adj {N n i : ℕ} (hi : i+1<n-1) :
    pathCov N n i (i+1) = pathCov N n 0 1 := by
  have hn : 3 ≤ n := by omega
  let v0 : Fin n := ⟨i,by omega⟩
  let v1 : Fin n := ⟨i+1,by omega⟩
  let v2 : Fin n := ⟨i+2,by omega⟩
  let a0 : Fin 3 := 0
  let a1 : Fin 3 := 1
  let a2 : Fin 3 := 2
  let v : Fin 3→Fin n := ![v0,v1,v2]
  have hinj : Function.Injective v := by
    intro a b h
    have h' := congrArg Fin.val h
    fin_cases a <;> fin_cases b <;> first | rfl | (simp [v,v0,v1,v2] at h')
  obtain ⟨σ,hσ⟩ := realize hn v hinj
  have h0 : σ (a0.castLE hn) = v0 := hσ a0
  have h1 : σ (a1.castLE hn) = v1 := hσ a1
  have h2 : σ (a2.castLE hn) = v2 := hσ a2
  have eq := cov_perm (N:=N) σ (a0.castLE hn) (a1.castLE hn) (a1.castLE hn) (a2.castLE hn)
  rw [h0, h1, h2] at eq
  exact eq

private theorem eq_away {N n i j : ℕ} (hi : i+1<j) (hj : j<n-1) :
    pathCov N n i j = pathCov N n 0 2 := by
  have hn : 4 ≤ n := by omega
  let v0 : Fin n := ⟨i,by omega⟩
  let v1 : Fin n := ⟨i+1,by omega⟩
  let v2 : Fin n := ⟨j,by omega⟩
  let v3 : Fin n := ⟨j+1,by omega⟩
  let a0 : Fin 4 := 0
  let a1 : Fin 4 := 1
  let a2 : Fin 4 := 2
  let a3 : Fin 4 := 3
  let v : Fin 4→Fin n := ![v0,v1,v2,v3]
  have hinj : Function.Injective v := by
    intro a b h
    have h' := congrArg Fin.val h
    fin_cases a <;> fin_cases b <;> first | rfl | (simp [v,v0,v1,v2,v3] at h' <;> omega)
  obtain ⟨σ,hσ⟩ := realize hn v hinj
  have h0 : σ (a0.castLE hn) = v0 := hσ a0
  have h1 : σ (a1.castLE hn) = v1 := hσ a1
  have h2 : σ (a2.castLE hn) = v2 := hσ a2
  have h3 : σ (a3.castLE hn) = v3 := hσ a3
  have eq := cov_perm (N:=N) σ (a0.castLE hn) (a1.castLE hn) (a2.castLE hn) (a3.castLE hn)
  rw [h0, h1, h2, h3] at eq
  exact eq
private theorem cov_ordered {N n i j : ℕ} (hi : i<n-1) (hj : j<n-1) (hle : i ≤ j) :
    pathCov N n i j = if i=j then pathCov N n 0 0 else
      if Nat.dist i j=1 then pathCov N n 0 1 else pathCov N n 0 2 := by
  by_cases h : i=j
  · subst j; simp [eq_diag hi]
  · rw [if_neg h]
    by_cases ha : j=i+1
    · subst j
      simp [Nat.dist, eq_adj hj]
    · have haway : i+1<j := by omega
      have hdist : Nat.dist i j ≠ 1 := by unfold Nat.dist; omega
      simp [hdist, eq_away haway hj]

private theorem covariance_classes {N n i j : ℕ} (hi : i<n-1) (hj : j<n-1) :
    pathCov N n i j = if i=j then pathCov N n 0 0 else
      if Nat.dist i j=1 then pathCov N n 0 1 else pathCov N n 0 2 := by
  rcases le_total i j with h|h
  · exact cov_ordered hi hj h
  · rw [cov_commut N n i j]
    simpa only [(eq_comm : j=i ↔ i=j), Nat.dist_comm j i] using (cov_ordered (N:=N) hj hi h)
private lemma path_forward (M : ℕ) (a : ℝ) :
    (∑ i ∈ range M, ∑ j ∈ range M, if j = i+1 then a else 0) =
    ((M-1 : ℕ) : ℝ) * a := by
  cases M with
  | zero => simp
  | succ k =>
    simp only [sum_ite_eq', mem_range, Nat.succ_sub_one]
    rw [sum_range_succ]
    simp only [lt_self_iff_false, if_false, add_zero]
    calc
      _ = ∑ _i ∈ range k, a := sum_congr rfl (fun i hi => by
        have h := mem_range.mp hi
        simp [show i+1 < k+1 by omega])
      _ = _ := by simp

/-- Multiplicities for ordered pairs of edges of an open chain with M edges. -/
theorem edge_pair_multiplicity (M : ℕ) (f : ℕ → ℕ → ℝ) (P Q R : ℝ)
    (hf : ∀ i < M, ∀ j < M, f i j =
      if i = j then P else if Nat.dist i j = 1 then Q else R) :
    (∑ i ∈ range M, ∑ j ∈ range M, f i j) =
    (M:ℝ)*P + 2*((M-1:ℕ):ℝ)*Q + ((M-1:ℕ):ℝ)*((M-2:ℕ):ℝ)*R := by
  let a := Q - R
  let b := P - R
  have hsplit (i j : ℕ) (hi : i < M) (hj : j < M) : f i j =
      R + (if j = i then b else 0) + (if j = i+1 then a else 0) +
        (if i = j+1 then a else 0) := by
    rw [hf i hi j hj]
    dsimp [a,b]
    by_cases h : i=j
    · subst j
      simp
    by_cases hu : j=i+1
    · have hd : Nat.dist i j = 1 := by unfold Nat.dist; omega
      have hd' : i ≠ j+1 := by omega
      rw [if_neg h, if_pos hd, if_neg (Ne.symm h), if_pos hu, if_neg hd']; ring
    by_cases hv : i=j+1
    · have hd : Nat.dist i j = 1 := by unfold Nat.dist; omega
      rw [if_neg h, if_pos hd, if_neg (Ne.symm h), if_neg hu, if_pos hv]; ring
    · have hd : Nat.dist i j ≠ 1 := by unfold Nat.dist; omega
      rw [if_neg h, if_neg hd, if_neg (Ne.symm h), if_neg hu, if_neg hv]; ring
  have hdiag : (∑ i ∈ range M, ∑ j ∈ range M, if j=i then b else 0) = M*b := by
    simp only [sum_ite_eq', mem_range]
    calc
      _ = ∑ _i ∈ range M, b := sum_congr rfl (fun i hi => if_pos (mem_range.mp hi))
      _ = _ := by simp
  have hback : (∑ i ∈ range M, ∑ j ∈ range M, if i=j+1 then a else 0) =
      ((M-1:ℕ):ℝ)*a := by
    rw [sum_comm]
    exact path_forward M a
  calc
    _ = ∑ i ∈ range M, ∑ j ∈ range M,
        (R + (if j=i then b else 0) + (if j=i+1 then a else 0) +
        (if i=j+1 then a else 0)) := sum_congr rfl (fun i hi =>
            sum_congr rfl (fun j hj => hsplit i j (mem_range.mp hi) (mem_range.mp hj)))
    _ = _ := by
      simp only [sum_add_distrib, hdiag, hback, path_forward]
      simp only [sum_const, card_range, nsmul_eq_mul]
      dsimp [a,b]
      cases M with
      | zero => simp
      | succ m => cases m with
        | zero => simp
        | succ k => simp [Nat.cast_add, Nat.cast_one]; ring


/-- Exact ordered-edge variance decomposition, valid also when fewer than four bins
exist. Terms of absent edge classes then have coefficient zero. -/
theorem linearVariance_edge_decomposition (N n : ℕ) :
    linearVariance N n =
      ((n-1:ℕ):ℝ)*pathCov N n 0 0 +
      2*((n-2:ℕ):ℝ)*pathCov N n 0 1 +
      ((n-2:ℕ):ℝ)*((n-3:ℕ):ℝ)*pathCov N n 0 2 := by
  rw [var_double]
  have h := edge_pair_multiplicity (n-1) (pathCov N n)
    (pathCov N n 0 0) (pathCov N n 0 1) (pathCov N n 0 2)
    (fun _ hi _ hj => covariance_classes hi hj)
  have h₁ : n-1-1 = n-2 := by omega
  have h₂ : n-1-2 = n-3 := by omega
  simpa only [h₁,h₂] using h

#print axioms linearVariance_edge_decomposition

private abbrev recoverMax {P : ℕ → ℕ → Prop} {Q : ℝ → ℝ → ℕ → Prop}
    (_ : (type_of% @OMA.S_arxiv_2611_14735.main) =
       (∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∃ k : ℕ, 0 < k ∧ ∀ N : ℕ, k ≤ N →
           (∃ n : ℕ, P N n) ∧ Q a b N)) := P

private abbrev maxP : ℕ → ℕ → Prop := recoverMax rfl
private abbrev recoverV {V : ℕ → ℕ → ℝ}
    (_ : maxP = (fun (N n : ℕ) => 2 ≤ n ∧ ∀ m : ℕ, 2 ≤ m → V N m ≤ V N n)) := V

noncomputable abbrev officialVariance : ℕ → ℕ → ℝ := recoverV rfl

theorem official_variance_decomposition (N n : ℕ) :
    officialVariance N n =
      ((n-1:ℕ):ℝ)*pathCov N n 0 0 +
      2*((n-2:ℕ):ℝ)*pathCov N n 0 1 +
      ((n-2:ℕ):ℝ)*((n-3:ℕ):ℝ)*pathCov N n 0 2 :=
  linearVariance_edge_decomposition N n

#print axioms official_variance_decomposition
end
end BanicEdges

/-! ## SparseVariance -/

namespace HistogramLocalization
open scoped BigOperators
noncomputable section
variable {α β : Type*} [Fintype α] [Fintype β]
def avg (f : α → ℝ) : ℝ := (∑ i, f i) / Fintype.card α
def var (f : α → ℝ) : ℝ := avg (fun i => (f i - avg f)^2)
theorem avg_mono {f g : α → ℝ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => h i)) (by positivity)
theorem avg_add (f g : α → ℝ) :
    avg (fun i => f i + g i) = avg f + avg g := by simp [avg,Finset.sum_add_distrib,add_div]
theorem avg_sub (f g : α → ℝ) :
    avg (fun i => f i - g i) = avg f - avg g := by simp [avg,Finset.sum_sub_distrib,sub_div]
theorem avg_smul (c : ℝ) (f : α → ℝ) :
    avg (fun i => c * f i) = c * avg f := by
  unfold avg
  rw [← Finset.mul_sum, mul_div_assoc]
theorem avg_const [Nonempty α] (c : ℝ) : avg (fun _ : α => c) = c := by
  have h : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [avg, mul_div_cancel_left₀ _ h]
theorem avg_moment [Nonempty α] (f : α → ℝ) (c : ℝ) :
    avg (fun i => (f i-c)^2) = avg (fun i => (f i)^2) - 2*c*avg f+c^2 := by
  have eq : (fun i => (f i-c)^2) = fun i => (f i)^2 - (2*c)*f i + c^2 := by funext; ring
  rw [eq,avg_add,avg_sub,avg_smul,avg_const]
theorem avg_square [Nonempty α] (f : α → ℝ) : (avg f)^2 ≤ avg (fun i => (f i)^2) := by
  have h := avg_mono (f:=fun _ : α => (0:ℝ)) (g:=fun i => (f i-avg f)^2) (fun i => sq_nonneg _)
  rw [avg_const,avg_moment] at h; nlinarith
theorem var_le [Nonempty α] (f : α → ℝ) (c : ℝ) : var f ≤ avg (fun i => (f i-c)^2) := by
  rw [var,avg_moment,avg_moment]; nlinarith [sq_nonneg (avg f-c)]
theorem var_eq [Nonempty α] (f : α → ℝ) : var f = avg (fun i => (f i)^2) - (avg f)^2 := by
  rw [var,avg_moment]; ring
theorem avg_cons {k : ℕ} (f : (Fin (k+1) → α) → ℝ) :
    avg f = avg (fun x : Fin k → α => avg (fun a : α => f (Fin.cons a x))) := by
  let e := Fin.consEquiv (fun _ : Fin (k+1) => α)
  have h := e.sum_comp f
  rw [Fintype.sum_prod_type] at h
  change (∑ i : α, ∑ x : Fin k → α, f (Fin.cons i x)) = ∑ z, f z at h
  rw [Finset.sum_comm] at h
  simp only [avg,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  rw [← h, ← Finset.sum_div, pow_succ, div_div, mul_comm (Fintype.card α : ℝ)]
theorem total_var {k : ℕ} [Nonempty α] (f : (Fin (k+1) → α) → ℝ) :
    var f = avg (fun x : Fin k → α => var (fun a : α => f (Fin.cons a x))) +
         var (fun x : Fin k → α => avg (fun a : α => f (Fin.cons a x))) := by
  simp only [var_eq,avg_sub]
  rw [avg_cons (fun y => (f y)^2),avg_cons f]
  ring
theorem tensor_variance [Nonempty α] (k : ℕ) (b : ℝ) (f : (Fin k → α) → ℝ)
    (h : ∀ (i : Fin k) (x : Fin k → α), ∃ c : ℝ,
        avg (fun a : α => (f (Function.update x i a)-c)^2) ≤ b) :
    var f ≤ k*b := by
  classical
  induction k with
  | zero => simp [var,avg]
  | succ k ih =>
    let g := fun x : Fin k → α => avg (fun a : α => f (Fin.cons a x))
    have ha (x : Fin k → α) : var (fun a : α => f (Fin.cons a x)) ≤ b := by
      obtain ⟨c,hc⟩ := h 0 (Fin.cons (Classical.choice (inferInstance : Nonempty α)) x)
      simp only [Fin.update_cons_zero] at hc
      exact (var_le _ c).trans hc
    have hmean := avg_mono ha
    rw [avg_const] at hmean
    have hg : var g ≤ k*b := by
      apply ih
      intro i x
      choose c hc using fun a : α => h i.succ (Fin.cons a x)
      refine ⟨avg c, ?_⟩
      have point (a : α) :
          (g (Function.update x i a) - avg c)^2 ≤
            avg (fun z : α => (f (Function.update (Fin.cons z x) i.succ a) - c z)^2) := by
        dsimp [g]; rw [← avg_sub]
        simp only [Fin.cons_update]
        exact avg_square _
      refine (avg_mono point).trans ?_
      have comm (F : α → α → ℝ) : avg (fun a => avg (fun z => F a z)) =
          avg (fun z => avg (fun a => F a z)) := by
        simp only [avg, ← Finset.sum_div]
        rw [Finset.sum_comm]
      rw [comm]
      simpa only [avg_const] using avg_mono hc
    rw [total_var]
    push_cast
    change _ + var g ≤ _
    linarith
end
end HistogramLocalization

namespace BanicSparseFinal
open Finset
def badInsertion {N n : ℕ} (x : Fin N → Fin n) (y : Fin n) : Prop :=
  y.val = 0 ∨ y.val+1=n ∨ ∃ j, Nat.dist (x j).val y.val ≤ 1

open Classical in
theorem badInsertion_count {N n : ℕ} (x : Fin N → Fin n) :
    (univ.filter (fun y => badInsertion x y)).card ≤ 3*N+2 := by
  let B (a : Fin n) := univ.filter (fun y : Fin n => Nat.dist a.val y.val ≤ 1)
  let ends := univ.filter (fun y : Fin n => y.val=0 ∨ y.val+1=n)
  have hB (a : Fin n) : (B a).card ≤ 3 := by
    let code (y : Fin n) : Fin 3 := ⟨min 2 (y.val+1-a.val), by omega⟩
    have h := card_le_card_of_injOn (s:=B a) (t:=univ) code (fun _ _ => mem_univ _) (by
      intro y hy z hz he
      have h1 := (mem_filter.mp hy).2; have h2 := (mem_filter.mp hz).2
      change Nat.dist a.val y.val ≤ 1 at h1
      change Nat.dist a.val z.val ≤ 1 at h2
      have h3 : min 2 (y.val+1-a.val) = min 2 (z.val+1-a.val) := congrArg Fin.val he
      dsimp [Nat.dist] at h1 h2
      apply Fin.ext; omega)
    simpa using h
  have he : ends.card ≤ 2 := by
    let code (y : Fin n) : Fin 2 := ⟨min 1 y.val, by omega⟩
    have h := card_le_card_of_injOn (s:=ends) (t:=univ) code (fun _ _ => mem_univ _) (by
      intro y hy z hz hh
      have hy' : y.val = 0 ∨ y.val+1=n := (mem_filter.mp hy).2
      have hz' : z.val = 0 ∨ z.val+1=n := (mem_filter.mp hz).2
      have h3 : min 1 y.val = min 1 z.val := congrArg Fin.val hh
      apply Fin.ext; omega)
    simpa using h
  have cover : univ.filter (fun y => badInsertion x y) ⊆ ends ∪ univ.biUnion (fun i => B (x i)) := by
    intro y hy
    rcases (mem_filter.mp hy).2 with h|h|⟨j,hj⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,Or.inl h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,Or.inr h⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,hj⟩⟩)
  have bc := card_biUnion_le_card_mul univ (fun i => B (x i)) 3 (fun i _ => hB _)
  simp at bc
  have h := (card_le_card cover).trans (card_union_le ..)
  omega
end BanicSparseFinal

namespace BanicSparseFinal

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
private def baseCount {N n : ℕ} (x : Fin N→Fin n) (i : Fin N) (k : ℕ) : ℕ :=
  (univ.filter fun j => j≠i ∧ (x j).val=k).card

private def updateBase {N n : ℕ} (x : Fin N→Fin n) (i : Fin N) : ℕ :=
  2 + ∑ j ∈ range (n-1), ((baseCount x i (j+1):ℤ)-(baseCount x i j:ℤ)).natAbs

private theorem upd_count {N n : ℕ} (x : Fin N→Fin n) (i : Fin N) (y : Fin n) (k : ℕ) :
    countBin (Function.update x i y) k = baseCount x i k + if y.val=k then 1 else 0 := by
  classical
  unfold countBin baseCount
  simp_rw [Finset.card_filter]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [ne_eq, not_true_eq_false, false_and, ite_false, add_zero, Function.update_self]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hji := (mem_erase.mp hj).1
  simp [hji]

private def edgeMark (k j : ℕ) : ℤ :=
  (if k=j+1 then 1 else 0) + (if k=j then 1 else 0)

private theorem mark_sum {n : ℕ} (y : Fin n) :
    (∑ j ∈ range (n-1), edgeMark y.val j) =
     (if 0<y.val then 1 else 0) + (if y.val+1<n then 1 else 0) := by
  unfold edgeMark
  rw [sum_add_distrib]
  have ht := y.isLt
  cases h : y.val with
  | zero =>
    by_cases ha : 1<n
    · have hb : 0<n-1 := by omega
      simp [ha,hb]
    · have hb : n-1=0 := by omega
      simp [ha,hb]
  | succ k =>
    have hk : k<n-1 := by omega
    by_cases ha : k+1+1<n
    · have hk' : k+1<n-1 := by omega
      simp [hk,hk',ha]
    · have hk' : ¬k+1<n-1 := by omega
      simp [hk,hk',ha]

private theorem update_stat_bound {N n : ℕ} (x : Fin N→Fin n) (i : Fin N) (y : Fin n) :
    |(linearStatistic (Function.update x i y) : ℤ) - updateBase x i| ≤ 4 := by
  unfold linearStatistic updateBase
  push_cast
  let d (j:ℕ) : ℤ := |(baseCount x i (j+1):ℤ)-baseCount x i j|
  let e (j:ℕ) : ℤ := |(countBin (Function.update x i y) (j+1):ℤ)-countBin (Function.update x i y) j|
  change |(∑ j ∈ range (n-1), e j) - (2 + ∑ j ∈ range (n-1), d j)| ≤ 4
  have hdiff (j:ℕ) : |e j - d j| ≤ edgeMark y.val j := by
    unfold e d edgeMark
    rw [upd_count, upd_count]
    by_cases h : y.val=j+1 <;> by_cases g : y.val=j <;> simp [h,g,abs, max_def] <;> split_ifs <;> omega
  have hm := mark_sum y
  have hu := sum_le_sum (s:=range (n-1)) fun j hj => (abs_le.mp (hdiff j)).2
  have hl := sum_le_sum (s:=range (n-1)) fun j hj => (abs_le.mp (hdiff j)).1
  rw [sum_sub_distrib] at hu hl
  rw [sum_neg_distrib] at hl
  rw [abs_le]
  split_ifs at hm <;> constructor <;> omega

private theorem update_stat_good {N n : ℕ} (x : Fin N→Fin n) (i : Fin N) (y : Fin n)
    (hlo : 0<y.val) (hhi : y.val+1<n)
    (hsep : ∀ j, j ≠ i → 1<Nat.dist (x j).val y.val) :
    linearStatistic (Function.update x i y) = updateBase x i := by
  have hz (k : ℕ) (hk : Nat.dist k y.val ≤ 1) : baseCount x i k = 0 := by
    unfold baseCount
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have h := (Finset.mem_filter.mp hj).2
    have := hsep j h.1
    rw [h.2] at this
    omega
  apply Int.ofNat_inj.mp
  unfold linearStatistic updateBase
  push_cast
  have hpoint (j:ℕ) :
      |(countBin (Function.update x i y) (j+1):ℤ)-countBin (Function.update x i y) j| =
       edgeMark y.val j + |(baseCount x i (j+1):ℤ)-baseCount x i j| := by
    rw [upd_count,upd_count]
    unfold edgeMark
    by_cases h : y.val=j+1
    · have g : y.val≠j := by omega
      have hzero := hz j (by simp [h,Nat.dist])
      have hz2 := hz (j+1) (by simp [h,Nat.dist])
      simp [h,hzero,hz2]
    · by_cases g : y.val=j
      · have hzero := hz (j+1) (by simp [g,Nat.dist])
        have hz2 := hz j (by simp [g,Nat.dist])
        simp [g,hzero,hz2]
      · simp [h,g]
  simp_rw [hpoint]
  rw [sum_add_distrib, mark_sum, if_pos hlo, if_pos hhi]
  norm_num

end BanicSparseFinal
namespace BanicSparseFinal
open Finset HistogramLocalization
theorem linearVariance_sparse_bound {N n : ℕ} (hn : 0 < n) :
    linearVariance N n ≤ 16 * N * (3*N+2) / n := by
  classical
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let F (x : Fin N → Fin n) := (linearStatistic x : ℝ)
  have hs := tensor_variance N (16*(3*(N:ℝ)+2)/n) F (by
    intro i x
    refine ⟨(updateBase x i : ℝ), ?_⟩
    have point (y : Fin n) : (F (Function.update x i y) - (updateBase x i : ℝ))^2 ≤
        (if badInsertion x y then 16 else 0) := by
      by_cases h : badInsertion x y
      · rw [if_pos h]
        have hc : |(linearStatistic (Function.update x i y) : ℝ) - updateBase x i| ≤ 4 := by
          exact_mod_cast update_stat_bound x i y
        obtain ⟨l,r⟩ := abs_le.mp hc
        dsimp [F]
        nlinarith [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr r)]
      · have hb := h
        simp only [badInsertion,not_or,not_exists,not_le] at hb
        have ee := update_stat_good x i y (by omega) (by have := y.isLt; omega) (fun j _ => hb.2.2 j)
        simp [F,h,ee]
    refine (avg_mono point).trans ?_
    rw [avg,Fintype.card_fin]
    have hcard : (((univ.filter (fun y => badInsertion x y)).card : ℕ) : ℝ) ≤ 3*(N:ℝ)+2 := by
      exact_mod_cast badInsertion_count x
    have hsum : (∑ y : Fin n, (if badInsertion x y then (16:ℝ) else 0)) =
        (univ.filter (fun y => badInsertion x y)).card * (16:ℝ) := by rw [← sum_filter]; simp
    rw [hsum]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith)
  have eq : linearVariance N n = var F := by
    simp only [linearVariance,F,var,avg,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  rw [eq]
  calc
    _ ≤ _ := hs
    _ = _ := by ring
end BanicSparseFinal

namespace BanicSparseFinal
private abbrev recoverMax {P : ℕ → ℕ → Prop} {Q : ℝ → ℝ → ℕ → Prop}
    (_ : (type_of% @_root_.OMA.S_arxiv_2611_14735.main) =
       (∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∃ k : ℕ, 0 < k ∧ ∀ N : ℕ, k ≤ N →
           (∃ n : ℕ, P N n) ∧ Q a b N)) := P
private abbrev maxP : ℕ → ℕ → Prop := recoverMax rfl
private abbrev recoverVariance {V : ℕ → ℕ → ℝ}
    (_ : maxP = (fun N n => 2 ≤ n ∧ ∀ m : ℕ, 2 ≤ m → V N m ≤ V N n)) := V
noncomputable abbrev upstreamVariance : ℕ → ℕ → ℝ := recoverVariance rfl
theorem sparse_variance_bound {N n : ℕ} (hn : 0 < n) :
    upstreamVariance N n ≤ 16 * N * (3*N+2) / n := linearVariance_sparse_bound hn
#print axioms sparse_variance_bound
end BanicSparseFinal
namespace BanicSparseFinal
theorem variance_at_many_bins {N n : ℕ} (hN : 2 ≤ N) (hn : 64*N ≤ n) :
    upstreamVariance N n ≤ N := by
  have hn' : 0 < n := by omega
  refine (sparse_variance_bound hn').trans ?_
  apply (div_le_iff₀ (show (0:ℝ)<n by exact_mod_cast hn')).2
  have h₁ : 2 ≤ (N:ℝ) := by exact_mod_cast hN
  have h₂ : 64*(N:ℝ) ≤ n := by exact_mod_cast hn
  have h₃ : (0:ℝ) ≤ N := by positivity
  nlinarith [mul_nonneg h₃ (sub_nonneg.mpr h₂),mul_nonneg h₃ (sub_nonneg.mpr h₁)]
theorem maximize_lt_sixtyFourN {N n : ℕ} (hN : 2 ≤ N) (hpeak : ∃ k : ℕ,
    2 ≤ k ∧ (N : ℝ) < upstreamVariance N k) (hm : maxP N n) : n < 64*N := by
  by_contra! h
  obtain ⟨k,hk,hV⟩ := hpeak
  exact (not_lt_of_ge (variance_at_many_bins hN h)) (lt_of_lt_of_le hV (hm.2 k hk))
#print axioms variance_at_many_bins
#print axioms maximize_lt_sixtyFourN
theorem gaussian_limit_lower : (21/20:ℝ) < 8/3 + (4*Real.sqrt 3-12)/Real.pi := by
  have h : (1732/1000:ℝ) < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg (3:ℝ)]
  have h2 : (21/20-8/3:ℝ)*Real.pi < 4*Real.sqrt 3-12 := by linarith [Real.pi_gt_d2]
  have := (lt_div_iff₀ Real.pi_pos).mpr h2
  linarith
theorem sparse_normalized_gap {N n : ℕ} (hN : 2 ≤ N) (hn : 64*N ≤ n) :
    upstreamVariance N n / N + 1/20 < 8/3 + (4*Real.sqrt 3-12)/Real.pi := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0<N)
  have hNorm : upstreamVariance N n / N ≤ 1 := (div_le_iff₀ hp).mpr (by simpa using variance_at_many_bins hN hn)
  linarith [gaussian_limit_lower]
#print axioms sparse_normalized_gap
end BanicSparseFinal

/-! ## DisjointIntegral -/

namespace OMA.MultinomialSharedSteps

open scoped BigOperators

variable {ι : Type*} [Fintype ι] {G : Type*} [AddCommMonoid G]

/-- Apply the possibly signed increment law with its affine weights. -/
def step (w : ι → ℝ) (δ : ι → G) (f : G → ℝ) (x : G) : ℝ :=
  ∑ i, w i * f (x + δ i)

/-- Applying any two finite translation kernels in either order gives the same value. -/
theorem step_comm (w v : ι → ℝ) (δ : ι → G) (f : G → ℝ) (x : G) :
    step w δ (step v δ f) x = step v δ (step w δ f) x := by
  simp only [step, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [add_right_comm x (δ i) (δ j)]
  ring

def walk (a b : ι → ℝ) (δ : ι → G) (f : G → ℝ) (t : ℝ) : ℕ → G → ℝ
  | 0 => f
  | k+1 => step (fun i => a i + t*b i) δ (walk a b δ f t k)

/-- Differentiate a single step, allowing its terminal function to vary. -/
theorem step_deriv (a b : ι → ℝ) (δ : ι → G) (f : ℝ → G → ℝ)
    (df : G → ℝ) (t : ℝ) (h : ∀ x, HasDerivAt (fun s => f s x) (df x) t) (x : G) :
    HasDerivAt (fun s => step (fun i => a i + s*b i) δ (f s) x)
      (step b δ (f t) x + step (fun i => a i+t*b i) δ df x) t := by
  simp only [step, ← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  have hw : HasDerivAt (fun s : ℝ => a i + s*b i) (b i) t := by
    simpa using (((hasDerivAt_id t).mul_const (b i)).const_add (a i))
  exact hw.mul (h (x + δ i))

theorem step_count (w : ι → ℝ) (δ : ι → G) (k : ℝ) (f : G → ℝ) (x : G) :
    step w δ (fun y => k*f y) x = k * step w δ f x := by
  simp only [step, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Differentiating an m+1 step law replaces one of its increments by the derivative law. -/
theorem walk_deriv (a b : ι → ℝ) (δ : ι → G) (f : G → ℝ) (t : ℝ) (m : ℕ) (x : G) :
    HasDerivAt (fun s => walk a b δ f s (m+1) x)
      ((m+1 : ℕ) * step b δ (walk a b δ f t m) x) t := by
  induction m generalizing x with
  | zero =>
    have h := step_deriv a b δ (fun _ => f) (fun _ => 0) t
      (fun y => hasDerivAt_const t (f y)) x
    simpa [walk, step] using h
  | succ m ih =>
    have h := step_deriv a b δ (fun s => walk a b δ f s (m+1))
      (fun y => ((m+1 : ℕ) : ℝ) * step b δ (walk a b δ f t m) y) t ih x
    change HasDerivAt (fun s => step (fun i => a i + s*b i) δ
      (walk a b δ f s (m+1)) x) _ _
    convert h using 1
    rw [step_count, step_comm (fun i => a i + t*b i) b]
    simp only [walk, Nat.cast_add, Nat.cast_one]
    ring

theorem zero_kernel (δ : ι → G) (f : G → ℝ) (x : G) : step 0 δ f x = 0 := by
  simp [step]

/-- The second derivative replaces two distinct increments, producing the falling factorial. -/
theorem walk_deriv_two (a b : ι → ℝ) (δ : ι → G) (f : G → ℝ) (t : ℝ) (m : ℕ) (x : G) :
    HasDerivAt (fun s => ((m+2 : ℕ) : ℝ) * step b δ (walk a b δ f s (m+1)) x)
      (((m+2 : ℕ) : ℝ)*((m+1 : ℕ) : ℝ) * step b δ (step b δ (walk a b δ f t m)) x) t := by
  have h := step_deriv b 0 δ (fun s => walk a b δ f s (m+1))
    (fun y => ((m+1 : ℕ) : ℝ) * step b δ (walk a b δ f t m) y) t
    (walk_deriv a b δ f t m) x
  have h' : HasDerivAt (fun s => step b δ (walk a b δ f s (m+1)) x)
      (((m+1 : ℕ) : ℝ)*step b δ (step b δ (walk a b δ f t m)) x) t := by
    simpa only [Pi.zero_apply, mul_zero, add_zero, zero_kernel, zero_add, step_count] using h
  simpa only [mul_assoc] using h'.const_mul ((m+2 : ℕ) : ℝ)

/-- A fixed signed step commutes to the observable at the last end of any finite walk. -/
theorem step_walk (a b c : ι → ℝ) (δ : ι → G) (f : G → ℝ) (t : ℝ) (m : ℕ) (x : G) :
    step c δ (walk a b δ f t m) x = walk a b δ (step c δ f) t m x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    change step c δ (step _ δ _) x = step _ δ _ x
    rw [step_comm c]
    rw [funext ih]

/-- Six possible signed changes of the two neighboring differences. -/
def jump : Fin 6 → ℤ × ℤ := ![(0,0),(1,0),(0,1),(-1,0),(0,-1),(1,1)]

/-- At t=0 the affected bins are disjoint; at t=1 the positive bin is shared. -/
noncomputable def disjoint (p : ℝ) : Fin 6 → ℝ := ![1-4*p,p,p,p,p,0]
noncomputable def slope (p : ℝ) : Fin 6 → ℝ := ![p,-p,-p,0,0,p]

theorem shared_step (p : ℝ) (f : ℤ × ℤ → ℝ) (u v : ℤ) :
    step (slope p) jump f (u,v) =
      p*(f (u+1,v+1)-f (u+1,v)-f (u,v+1)+f (u,v)) := by
  simp [step, jump, slope, Fin.sum_univ_succ, Prod.mk_add_mk]
  ring

def absZ (j : ℤ) : ℝ := (|j| : ℤ)

theorem absZ_second (j : ℤ) :
    absZ (j+1+1) - 2*absZ (j+1) + absZ j = if j = -1 then 2 else 0 := by
  by_cases hp : 0 ≤ j
  · have h₁ : 0 ≤ j+1 := by omega
    have h₂ : 0 ≤ j+1+1 := by omega
    have hn : j ≠ -1 := by omega
    simp [absZ,abs_of_nonneg hp,abs_of_nonneg h₁,abs_of_nonneg h₂,hn]
    <;> ring
  by_cases he : j = -1
  · subst j
    norm_num [absZ]
  · have h₀ : j ≤ 0 := by omega
    have h₁ : j+1 ≤ 0 := by omega
    have h₂ : j+1+1 ≤ 0 := by omega
    simp [absZ,abs_of_nonpos h₀,abs_of_nonpos h₁,abs_of_nonpos h₂,he]
    <;> ring

def edgeProduct (x : ℤ × ℤ) : ℝ := absZ x.1 * absZ x.2

theorem shared_first_product (p : ℝ) (u v : ℤ) :
    step (slope p) jump edgeProduct (u,v) =
      p*(absZ (u+1)-absZ u)*(absZ (v+1)-absZ v) := by
  rw [shared_step]
  simp only [edgeProduct]
  ring

theorem shared_second_product (p : ℝ) (u v : ℤ) :
    step (slope p) jump (step (slope p) jump edgeProduct) (u,v) =
      if u = -1 ∧ v = -1 then 4*p^2 else 0 := by
  rw [shared_step]
  simp only [shared_first_product]
  calc
    _ = p^2 * (absZ (u+1+1)-2*absZ (u+1)+absZ u) *
      (absZ (v+1+1)-2*absZ (v+1)+absZ v) := by ring
    _ = _ := by rw [absZ_second, absZ_second]; split_ifs <;> simp_all <;> ring

/-- The second derivative is a multiple of an exact two-dimensional point probability. -/
theorem shared_second_derivative (p t : ℝ) (m : ℕ) (x : ℤ × ℤ) :
    HasDerivAt
      (fun s => ((m+2 : ℕ) : ℝ) * step (slope p) jump
        (walk (disjoint p) (slope p) jump edgeProduct s (m+1)) x)
      (((m+2 : ℕ) : ℝ)*((m+1 : ℕ) : ℝ) * walk (disjoint p) (slope p) jump
        (fun y => if y.1 = -1 ∧ y.2 = -1 then 4*p^2 else 0) t m x) t := by
  have h := walk_deriv_two (disjoint p) (slope p) jump edgeProduct t m x
  have hfun (g : ℤ × ℤ → ℝ) : step (slope p) jump
      (walk (disjoint p) (slope p) jump g t m) =
      walk (disjoint p) (slope p) jump (step (slope p) jump g) t m :=
    funext (step_walk _ _ _ _ _ _ _)
  rw [hfun, hfun] at h
  have hg : step (slope p) jump (step (slope p) jump edgeProduct) =
      (fun y => if y.1 = -1 ∧ y.2 = -1 then 4*p^2 else 0) := by
    funext ⟨u,v⟩
    exact shared_second_product p u v
  rwa [hg] at h

#print axioms walk_deriv
#print axioms shared_second_derivative

/-- Average over the two independently reflected coordinates. -/
noncomputable def reflectAvg (f : ℤ × ℤ → ℝ) (x : ℤ × ℤ) : ℝ :=
  (f x + f (-x.1,x.2) + f (x.1,-x.2) + f (-x.1,-x.2))/4

theorem disjoint_step (p : ℝ) (f : ℤ × ℤ → ℝ) (u v : ℤ) :
    step (disjoint p) jump f (u,v) = (1-4*p)*f (u,v) + p*f (u+1,v) +
      p*f (u,v+1) + p*f (u-1,v) + p*f (u,v-1) := by
  simp [step,disjoint,jump,Fin.sum_univ_succ,Prod.mk_add_mk,sub_eq_add_neg]
  ring

theorem disjoint_reflect (p : ℝ) (f : ℤ × ℤ → ℝ) (u v : ℤ) :
    reflectAvg (step (disjoint p) jump f) (u,v) =
      step (disjoint p) jump (reflectAvg f) (u,v) := by
  simp only [reflectAvg, disjoint_step, neg_add, sub_eq_add_neg, neg_neg]
  ring_nf

theorem walk_reflect (p : ℝ) (f : ℤ × ℤ → ℝ) (m : ℕ) (x : ℤ × ℤ) :
    reflectAvg (walk (disjoint p) (slope p) jump f 0 m) x =
    walk (disjoint p) (slope p) jump (reflectAvg f) 0 m x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rcases x with ⟨u,v⟩
    simp only [walk, zero_mul, add_zero]
    rw [disjoint_reflect, funext ih]

theorem absZ_sym_first (j : ℤ) :
    (absZ (j+1)-absZ j)+(absZ (-j+1)-absZ (-j)) = if j=0 then 2 else 0 := by
  rcases lt_trichotomy j 0 with h|h|h
  · have ha : j+1 ≤ 0 := by omega
    have hb : 0 ≤ -j+1 := by omega
    have hc : 0 ≤ -j := by omega
    simp [absZ,abs_of_nonpos ha,abs_of_nonpos h.le,abs_of_nonneg hb,
      abs_of_nonneg hc,h.ne]
  · subst j
    norm_num [absZ]
  · have ha : 0 ≤ j+1 := by omega
    have hb : -j+1 ≤ 0 := by omega
    have hc : -j ≤ 0 := by omega
    simp [absZ,abs_of_nonneg ha,abs_of_nonneg h.le,abs_of_nonpos hb,
      abs_of_nonpos hc,h.ne']

theorem reflect_first_product (p : ℝ) (u v : ℤ) :
    reflectAvg (step (slope p) jump edgeProduct) (u,v) =
      if u=0 ∧ v=0 then p else 0 := by
  simp only [reflectAvg, shared_first_product]
  calc
    _ = p/4 * ((absZ (u+1)-absZ u)+(absZ (-u+1)-absZ (-u))) *
      ((absZ (v+1)-absZ v)+(absZ (-v+1)-absZ (-v))) := by ring
    _ = _ := by rw [absZ_sym_first,absZ_sym_first]; split_ifs <;> simp_all <;> ring

theorem shared_first_at_zero (p : ℝ) (m : ℕ) :
    HasDerivAt (fun s => walk (disjoint p) (slope p) jump edgeProduct s (m+1) (0,0))
      (((m+1:ℕ):ℝ) * walk (disjoint p) (slope p) jump
        (fun x => if x.1=0 ∧ x.2=0 then p else 0) 0 m (0,0)) 0 := by
  have h := walk_deriv (disjoint p) (slope p) jump edgeProduct 0 m (0,0)
  rw [step_walk] at h
  have hr (f : ℤ × ℤ → ℝ) : reflectAvg f (0,0) = f (0,0) := by simp [reflectAvg]; ring
  have hrw := walk_reflect p (step (slope p) jump edgeProduct) m (0,0)
  rw [hr] at hrw
  have hs : reflectAvg (step (slope p) jump edgeProduct) =
      (fun x => if x.1=0 ∧ x.2=0 then p else 0) := by
    funext ⟨u,v⟩
    exact reflect_first_product p u v
  rw [hrw,hs] at h
  exact h

#print axioms shared_first_at_zero

/-- Two disjoint bin differences as an ordinary uniform draw among m+4 labels. -/
def disjointLabel (m : ℕ) : Fin (m+4) → ℤ × ℤ := Fin.cases (1,0)
  (Fin.cases (0,1) (Fin.cases (-1,0) (Fin.cases (0,-1) (fun _ => (0,0)))))

/-- Two positively oriented differences sharing their first bin, among m+3 labels. -/
def adjacentLabel (m : ℕ) : Fin (m+3) → ℤ × ℤ := Fin.cases (1,1)
  (Fin.cases (-1,0) (Fin.cases (0,-1) (fun _ => (0,0))))

theorem disjoint_uniform (m : ℕ) (f : ℤ × ℤ → ℝ) (u v : ℤ) :
    step (disjoint (((m:ℝ)+4)⁻¹)) jump f (u,v) =
    (∑ i : Fin (m+4), f ((u,v)+disjointLabel m i)) / ((m:ℝ)+4) := by
  rw [disjoint_step]
  simp [disjointLabel, Fin.sum_univ_succ, Prod.mk_add_mk, sub_eq_add_neg]
  have h : (m:ℝ)+4 ≠ 0 := by positivity
  field_simp
  <;> ring

theorem adjacent_uniform (m : ℕ) (f : ℤ × ℤ → ℝ) (u v : ℤ) :
    step (fun i => disjoint (((m:ℝ)+3)⁻¹) i + slope (((m:ℝ)+3)⁻¹) i) jump f (u,v) =
    (∑ i : Fin (m+3), f ((u,v)+adjacentLabel m i)) / ((m:ℝ)+3) := by
  simp [step, disjoint, jump, slope, adjacentLabel, Fin.sum_univ_succ, Prod.mk_add_mk,
    sub_eq_add_neg]
  have h : (m:ℝ)+3 ≠ 0 := by positivity
  field_simp
  <;> ring

#print axioms disjoint_uniform
#print axioms adjacent_uniform

/-- Any affine finite step kernel that agrees with a uniform label law has the
explicit uniform word average at each time.  The observed state is the sum
of the jumps, including repetitions of any labels. -/
theorem uniform_words {L : Type*} [Fintype L] (J : L → G) (a b : ι → ℝ)
    (δ : ι → G) (t : ℝ)
    (hs : ∀ (f : G → ℝ) (x : G), step (fun i => a i+t*b i) δ f x =
        (∑ i : L, f (x + J i))/(Fintype.card L : ℝ))
    (N : ℕ) (f : G → ℝ) (x : G) :
    walk a b δ f t N x =
      (∑ l : Fin N → L, f (x + ∑ j : Fin N, J (l j)))/(Fintype.card L : ℝ)^N := by
  induction N generalizing x with
  | zero => simp [walk]
  | succ N ih =>
    change step (fun i => a i+t*b i) δ (walk a b δ f t N) x = _
    rw [hs]
    simp_rw [ih]
    let e := Fin.consEquiv (fun _ : Fin (N+1) => L)
    rw [← e.sum_comp (fun l => f (x + ∑ j : Fin (N+1), J (l j))),
      Fintype.sum_prod_type]
    simp only [e, Fin.consEquiv, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ, add_assoc, Nat.succ_eq_add_one, pow_succ, div_eq_mul_inv,
      mul_inv_rev, Finset.sum_mul, mul_assoc, mul_comm]
    simp only [Finset.mul_sum]

#print axioms uniform_words


theorem disjoint_uniform_words (m N : ℕ) (f : ℤ × ℤ → ℝ) (x : ℤ × ℤ) :
    walk (disjoint (((m:ℝ)+4)⁻¹)) (slope (((m:ℝ)+4)⁻¹)) jump f 0 N x =
      (∑ l : Fin N → Fin (m+4), f (x + ∑ j, disjointLabel m (l j)))/((m:ℝ)+4)^N := by
  have hs (g : ℤ × ℤ → ℝ) (y : ℤ × ℤ) :
      step (fun i => disjoint (((m:ℝ)+4)⁻¹) i + 0*slope (((m:ℝ)+4)⁻¹) i) jump g y =
      (∑ i, g (y+disjointLabel m i))/(Fintype.card (Fin (m+4)) : ℝ) := by
    rcases y with ⟨u,v⟩
    simpa using disjoint_uniform m g u v
  simpa using uniform_words (disjointLabel m) _ _ jump 0 hs N f x

theorem adjacent_uniform_words (m N : ℕ) (f : ℤ × ℤ → ℝ) (x : ℤ × ℤ) :
    walk (disjoint (((m:ℝ)+3)⁻¹)) (slope (((m:ℝ)+3)⁻¹)) jump f 1 N x =
      (∑ l : Fin N → Fin (m+3), f (x + ∑ j, adjacentLabel m (l j)))/((m:ℝ)+3)^N := by
  have hs (g : ℤ × ℤ → ℝ) (y : ℤ × ℤ) :
      step (fun i => disjoint (((m:ℝ)+3)⁻¹) i + 1*slope (((m:ℝ)+3)⁻¹) i) jump g y =
      (∑ i, g (y+adjacentLabel m i))/(Fintype.card (Fin (m+3)) : ℝ) := by
    rcases y with ⟨u,v⟩
    simpa using adjacent_uniform m g u v
  simpa using uniform_words (adjacentLabel m) _ _ jump 1 hs N f x

#print axioms disjoint_uniform_words
#print axioms adjacent_uniform_words

theorem walk_continuous (a b : ι → ℝ) (δ : ι → G) (f : G → ℝ) (k : ℕ) (x : G) :
    Continuous (fun s => walk a b δ f s k x) := by
  cases k with
  | zero => exact continuous_const
  | succ k =>
    exact continuous_iff_continuousAt.mpr fun t => (walk_deriv a b δ f t k x).continuousAt

/-- Integration over the sharing parameter expresses the adjacent edge-product
moment in terms of the disjoint moment and two finite local probabilities. -/
theorem finite_interpolation_identity (p : ℝ) (m : ℕ) :
    walk (disjoint p) (slope p) jump edgeProduct 1 (m+2) (0,0) =
      walk (disjoint p) (slope p) jump edgeProduct 0 (m+2) (0,0) +
      ((m+2:ℕ):ℝ) * walk (disjoint p) (slope p) jump
        (fun y => if y.1=0 ∧ y.2=0 then p else 0) 0 (m+1) (0,0) +
      ∫ t : ℝ in 0..1, (1-t) * (((m+2 : ℕ) : ℝ)*((m+1 : ℕ) : ℝ) *
        walk (disjoint p) (slope p) jump
          (fun y => if y.1 = -1 ∧ y.2 = -1 then 4*p^2 else 0) t m (0,0)) := by
  let H := fun t => walk (disjoint p) (slope p) jump edgeProduct t (m+2) (0,0)
  let D := fun t => ((m+2:ℕ):ℝ) * step (slope p) jump
    (walk (disjoint p) (slope p) jump edgeProduct t (m+1)) (0,0)
  let W := fun t => ((m+2 : ℕ) : ℝ)*((m+1 : ℕ) : ℝ) * walk (disjoint p) (slope p) jump
      (fun y => if y.1 = -1 ∧ y.2 = -1 then 4*p^2 else 0) t m (0,0)
  have hH (t : ℝ) : HasDerivAt H (D t) t :=
    walk_deriv (disjoint p) (slope p) jump edgeProduct t (m+1) (0,0)
  have hD (t : ℝ) : HasDerivAt D (W t) t := shared_second_derivative p t m (0,0)
  have h0 := (hH 0).unique (shared_first_at_zero p (m+1))
  have hW : Continuous W :=
    continuous_const.mul (walk_continuous (disjoint p) (slope p) jump _ m (0,0))
  have hc : Continuous (fun t : ℝ => (1-t)*W t) :=
    (continuous_const.sub continuous_id).mul hW
  have hd (t : ℝ) : HasDerivAt (fun t => H t + (1-t)*D t) ((1-t)*W t) t := by
    have gz : HasDerivAt (fun s : ℝ => 1-s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    apply ((hH t).add (gz.mul (hD t))).congr_deriv
    change D t + (-1*D t+(1-t)*W t) = _
    ring
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t (_ : t ∈ Set.uIcc (0:ℝ) 1) => hd t) (hc.intervalIntegrable 0 1)
  simp only [sub_self, zero_mul, add_zero, sub_zero, one_mul] at hh
  change H 1 = H 0 + _ + ∫ t : ℝ in 0..1, (1-t)*W t
  rw [hh, ← h0]
  ring

#print axioms finite_interpolation_identity

/-- A translation-kernel eigenfunction diagonalizes every convolution power. -/
theorem walk_eigen (a b : ι → ℝ) (δ : ι → G) (t c : ℝ) (f : G → ℝ)
    (he : ∀ x, step (fun i => a i + t*b i) δ f x = c*f x)
    (m : ℕ) (x : G) : walk a b δ f t m x = c^m * f x := by
  induction m generalizing x with
  | zero => simp [walk]
  | succ m ih =>
    simp only [walk,funext ih,step_count,he,pow_succ]
    ring

noncomputable def cosinePair (r s : ℝ) (k : ℤ × ℤ) : ℝ :=
  Real.cos ((k.1:ℝ)*r)*Real.cos ((k.2:ℝ)*s)

noncomputable def disjointSymbol (p r s : ℝ) : ℝ :=
  1-2*p*(1-Real.cos r)-2*p*(1-Real.cos s)

theorem disjoint_cos_eigen (p r s : ℝ) (x : ℤ × ℤ) :
    step (disjoint p) jump (cosinePair r s) x = disjointSymbol p r s * cosinePair r s x := by
  rcases x with ⟨u,v⟩
  rw [disjoint_step]
  simp only [cosinePair,disjointSymbol,Int.cast_add,Int.cast_one,Int.cast_sub,add_mul,sub_mul,
    one_mul,Real.cos_add,Real.cos_sub]
  ring

theorem disjoint_characteristic (p r s : ℝ) (m : ℕ) :
    walk (disjoint p) (slope p) jump (cosinePair r s) 0 m (0,0) =
      (disjointSymbol p r s)^m := by
  have h := walk_eigen (disjoint p) (slope p) jump 0 (disjointSymbol p r s) (cosinePair r s)
    (by simpa using disjoint_cos_eigen p r s) m (0,0)
  simpa [cosinePair] using h

#print axioms disjoint_characteristic

end OMA.MultinomialSharedSteps


namespace OMA.MultinomialDiscreteFourier

open MeasureTheory Real

/-- The continuous extension of (1-cos(k*t))/(1-cos t), with k a nonnegative integer. -/
noncomputable def kernel : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 1
  | k+2, t => 2*kernel (k+1) t-kernel k t+2*Real.cos (((k+1:ℕ):ℝ)*t)

theorem kernel_continuous (k : ℕ) : Continuous (kernel k) := by
  induction k using Nat.twoStepInduction with
  | zero => exact continuous_const
  | one => exact continuous_const
  | more k h₀ h₁ =>
    exact ((continuous_const.mul h₁).sub h₀).add
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))

theorem kernel_times (k : ℕ) (t : ℝ) :
    (1-Real.cos t)*kernel k t = 1-Real.cos ((k:ℝ)*t) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [kernel]
  | one => simp [kernel]
  | more k h₀ h₁ =>
    have hc : Real.cos (((k:ℝ)+2)*t) + Real.cos ((k:ℝ)*t) =
        2 * Real.cos (((k:ℝ)+1)*t) * Real.cos t := by
      have hp : ((k:ℝ)+1)*t+t=((k:ℝ)+2)*t := by ring
      have hm : ((k:ℝ)+1)*t-t=(k:ℝ)*t := by ring
      rw [← hp, ← hm, Real.cos_add, Real.cos_sub]
      ring
    simp only [Nat.cast_add, Nat.cast_one] at h₁
    simp only [kernel, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    linear_combination -h₀ + 2*h₁ + hc

theorem integral_cos_nat_succ (k : ℕ) :
    (∫ t : ℝ in -Real.pi..Real.pi, Real.cos (((k+1 : ℕ) : ℝ)*t)) = 0 := by
  let c : ℝ := (k+1:ℕ)
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hder (t : ℝ) : HasDerivAt (fun t : ℝ => Real.sin (c*t)) (Real.cos (c*t)*c) t := by
    exact (hasDerivAt_const_mul c).sin
  have hi : Continuous (fun t : ℝ => Real.cos (c*t)*c) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
    (hi.intervalIntegrable (μ := volume) (-Real.pi) Real.pi)
  rw [intervalIntegral.integral_mul_const, mul_neg, Real.sin_neg] at h
  dsimp [c] at h
  rw [Real.sin_nat_mul_pi, neg_zero, sub_zero] at h
  exact (mul_eq_zero.mp h).resolve_right hc

theorem kernel_integral (k : ℕ) :
    (∫ t : ℝ in -Real.pi..Real.pi, kernel k t) = 2*Real.pi*(k:ℝ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [kernel]
  | one => simp [kernel]; ring
  | more k h₀ h₁ =>
    have hC : Continuous (fun t : ℝ => Real.cos (((k+1:ℕ):ℝ)*t)) := by fun_prop
    have ha := (continuous_const.mul (kernel_continuous (k+1)) :
      Continuous (fun t : ℝ => 2*kernel (k+1) t)).intervalIntegrable (μ := volume) (-Real.pi) Real.pi
    have hb := (kernel_continuous k).intervalIntegrable (μ := volume) (-Real.pi) Real.pi
    have hc := (continuous_const.mul hC :
      Continuous (fun t : ℝ => 2*Real.cos (((k+1:ℕ):ℝ)*t))).intervalIntegrable (μ := volume) (-Real.pi) Real.pi
    change (∫ t : ℝ in -Real.pi..Real.pi, (2*kernel (k+1) t-kernel k t)+
      2*Real.cos (((k+1:ℕ):ℝ)*t)) = _
    have he := intervalIntegral.integral_add (ha.sub hb) hc
    have he₂ := intervalIntegral.integral_sub ha hb
    simp only [Pi.mul_apply, Pi.sub_apply] at he he₂
    rw [he, he₂,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h₀,h₁,
      integral_cos_nat_succ]
    push_cast
    ring

/-- A nonsingular expression for the actual Fourier integrand of either signed edge. -/
theorem kernel_int_times (d : ℤ) (t : ℝ) :
    (1-Real.cos t)*kernel d.natAbs t=1-Real.cos ((d:ℝ)*t) := by
  rw [kernel_times]
  rw [Nat.cast_natAbs, Int.cast_abs]
  rcases le_total 0 (d:ℝ) with hp|hn
  · rw [abs_of_nonneg hp]
  · rw [abs_of_nonpos hn, neg_mul, Real.cos_neg]

/-- Absolute edge size equals a normalized integral valid for both signs and at zero. -/
theorem abs_int_integral (d : ℤ) :
    ((|d|:ℤ):ℝ) = (∫ t : ℝ in -Real.pi..Real.pi, kernel d.natAbs t)/(2*Real.pi) := by
  rw [kernel_integral, mul_div_cancel_left₀ _ (by positivity)]
  exact (Nat.cast_natAbs d).symm

/-- Exact Fourier covariance numerator for any two disjoint step symbols. -/
theorem disjoint_power_difference (a b : ℝ) (m : ℕ) :
    (1-a-b)^(m+1) - ((1-a)*(1-b))^(m+1) =
      -(a*b)*((m+1:ℕ):ℝ)*(∫ u : ℝ in 0..1, (1-a-b+u*(a*b))^m) := by
  let f := fun u : ℝ => 1-a-b+u*(a*b)
  have hd (u : ℝ) : HasDerivAt f (a*b) u := by
    simpa [f] using (((hasDerivAt_id u).mul_const (a*b)).const_add (1-a-b))
  have hh (u : ℝ) : HasDerivAt (fun t => (f t)^(m+1))
      ((((m+1:ℕ):ℝ)*(a*b))*(f u)^m) u := by
    apply ((hd u).pow (m+1)).congr_deriv
    simp
    ring
  have hc : Continuous (fun u : ℝ => (((m+1:ℕ):ℝ)*(a*b))*(f u)^m) := by
    dsimp [f]; fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hh t)
    (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at h
  dsimp [f] at h
  have hOne : 1-a-b+1*(a*b)=(1-a)*(1-b) := by ring
  rw [hOne, zero_mul, add_zero] at h
  linear_combination h

#print axioms abs_int_integral
#print axioms disjoint_power_difference
end OMA.MultinomialDiscreteFourier
namespace OMA.MultinomialSharedSteps

open OMA.MultinomialDiscreteFourier

/-- Finite expectation after the two disjoint oriented differences have been followed. -/
noncomputable def disjointMean (p : ℝ) (N : ℕ) :
    (ℤ × ℤ → ℝ) →ₗ[ℝ] ℝ where
  toFun f := walk (disjoint p) (slope p) jump f 0 N (0,0)
  map_add' f g := by
    have hA (m : ℕ) (x : ℤ × ℤ) :
        walk (disjoint p) (slope p) jump (f+g) 0 m x =
        walk (disjoint p) (slope p) jump f 0 m x +
        walk (disjoint p) (slope p) jump g 0 m x := by
      induction m generalizing x with
      | zero => rfl
      | succ m ih => simp only [walk, step, ih, mul_add, Finset.sum_add_distrib]
    exact hA N (0,0)
  map_smul' c f := by
    have hA (m : ℕ) (x : ℤ × ℤ) :
        walk (disjoint p) (slope p) jump (c•f) 0 m x =
        c*walk (disjoint p) (slope p) jump f 0 m x := by
      induction m generalizing x with
      | zero => rfl
      | succ m ih => simp only [walk,funext ih,step_count]
    exact hA N (0,0)

theorem disjoint_mass (p : ℝ) (N : ℕ) :
    disjointMean p N 1 = 1 := by
  have h := disjoint_characteristic p 0 0 N
  have he : cosinePair 0 0 = 1 := by funext x; simp [cosinePair]
  simpa [disjointMean,he,disjointSymbol] using h

noncomputable def pairCov (E : (ℤ × ℤ → ℝ) →ₗ[ℝ] ℝ) (f g : ℤ × ℤ → ℝ) : ℝ :=
  E (f*g) - E f * E g

theorem cov_scale (E : (ℤ × ℤ → ℝ) →ₗ[ℝ] ℝ) (a b : ℝ) (f g : ℤ × ℤ → ℝ) :
    pairCov E (a•f) (b•g) = a*b*pairCov E f g := by
  have h : (a•f)*(b•g) = (a*b)•(f*g) := by
    funext x; simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul];ring
  simp only [pairCov,h,map_smul,smul_eq_mul]
  ring

theorem cov_complement (E : (ℤ × ℤ → ℝ) →ₗ[ℝ] ℝ) (hE : E 1=1) (f g : ℤ × ℤ → ℝ) :
    pairCov E (1-f) (1-g) = pairCov E f g := by
  have h : (1-f)*(1-g) = 1-f-g+f*g := by ring
  simp only [pairCov,h,map_sub,map_add,hE]
  ring

/-- Disjoint Fourier covariance identity after multiplying away the two Fejér denominators.
The identity also holds at the exceptional frequencies where a denominator vanishes. -/
theorem disjoint_kernel_covariance (p r s : ℝ) (N : ℕ) :
    (1-Real.cos r)*(1-Real.cos s)*pairCov (disjointMean p N)
      (fun x => kernel x.1.natAbs r) (fun x => kernel x.2.natAbs s) =
      disjointSymbol p r s ^ N - (disjointSymbol p r 0)^N*(disjointSymbol p 0 s)^N := by
  let K : ℤ × ℤ → ℝ := fun x => kernel x.1.natAbs r
  let L : ℤ × ℤ → ℝ := fun x => kernel x.2.natAbs s
  let A : ℤ × ℤ → ℝ := fun x => Real.cos ((x.1:ℝ)*r)
  let B : ℤ × ℤ → ℝ := fun x => Real.cos ((x.2:ℝ)*s)
  have hK : (1-Real.cos r) • K = 1-A := by
    funext x;exact kernel_int_times x.1 r
  have hL : (1-Real.cos s) • L = 1-B := by
    funext x;exact kernel_int_times x.2 s
  have hA : cosinePair r 0 = A := by funext x; simp [A,cosinePair]
  have hB : cosinePair 0 s = B := by funext x; simp [B,cosinePair]
  have hAB : cosinePair r s = A*B := rfl
  have get (i j : ℝ) : disjointMean p N (cosinePair i j) = disjointSymbol p i j ^ N :=
    disjoint_characteristic p i j N
  change (1-Real.cos r)*(1-Real.cos s)*pairCov (disjointMean p N) K L = _
  rw [←cov_scale,hK,hL,cov_complement _ (disjoint_mass p N),pairCov,←hAB,←hA,←hB,
    get,get,get]

#print axioms disjoint_kernel_covariance
end OMA.MultinomialSharedSteps
namespace OMA.MultinomialSharedSteps

open OMA.MultinomialDiscreteFourier MeasureTheory

theorem disjoint_covariance_local (p r s : ℝ) (m : ℕ) (hr : 1-Real.cos r ≠ 0)
    (hs : 1-Real.cos s ≠ 0) :
    pairCov (disjointMean p (m+1)) (fun x => kernel x.1.natAbs r)
      (fun x => kernel x.2.natAbs s) =
    -4*p^2*((m+1:ℕ):ℝ)*∫ u : ℝ in 0..1, (1-2*p*(1-Real.cos r)-2*p*(1-Real.cos s)+
       u*((2*p*(1-Real.cos r))*(2*p*(1-Real.cos s))))^m := by
  have ht := disjoint_kernel_covariance p r s (m+1)
  have hi := disjoint_power_difference (2*p*(1-Real.cos r)) (2*p*(1-Real.cos s)) m
  simp only [disjointSymbol, Real.cos_zero, sub_self, mul_zero, sub_zero, ←mul_pow] at ht
  rw [hi] at ht
  apply mul_left_cancel₀ (mul_ne_zero hr hs)
  rw [ht]
  ring

variable {ι : Type*} [Fintype ι] {G : Type*} [AddCommMonoid G]

theorem kernel_walk_time_continuous (a b : ι → ℝ) (δ : ι → G) (s : ℝ) (k : ℕ)
    (f : ℝ → G → ℝ) (hf : ∀ x, Continuous (fun u => f u x)) (x : G) :
    Continuous (fun u => walk a b δ (f u) s k x) := by
  induction k generalizing x with
  | zero => exact hf x
  | succ k ih =>
    change Continuous (fun u => ∑ i, (a i+s*b i)*walk a b δ (f u) s k (x+δ i))
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (ih (x+δ i))

/-- Exchange a finite (possibly signed) walk and an ordinary interval integral. -/
theorem walk_exchange (a b : ι → ℝ) (δ : ι → G) (s : ℝ) (k : ℕ)
    (f : ℝ → G → ℝ) (hf : ∀ x, Continuous (fun u => f u x))
    (l r : ℝ) (x : G) :
    (∫ u : ℝ in l..r, walk a b δ (f u) s k x) =
    walk a b δ (fun y => ∫ u : ℝ in l..r, f u y) s k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [walk,step]
    have h (i : ι) : Continuous (fun u => (a i+s*b i)*walk a b δ (f u) s k (x+δ i)) :=
      continuous_const.mul (kernel_walk_time_continuous a b δ s k f hf _)
    rw [intervalIntegral.integral_finsetSum (fun i _ => (h i).intervalIntegrable l r)]
    apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_const_mul, ih]

theorem disjoint_mean_continuous (p : ℝ) (N : ℕ) (f : ℝ → ℤ × ℤ → ℝ)
    (hf : ∀ x, Continuous (fun t => f t x)) :
    Continuous (fun t => disjointMean p N (f t)) :=
  kernel_walk_time_continuous _ _ _ _ _ f hf _

theorem disjoint_mean_exchange (p : ℝ) (N : ℕ) (f : ℝ → ℤ × ℤ → ℝ)
    (hf : ∀ x, Continuous (fun t => f t x)) (l r : ℝ) :
    (∫ t : ℝ in l..r, disjointMean p N (f t)) =
      disjointMean p N (fun x => ∫ t : ℝ in l..r, f t x) :=
  walk_exchange _ _ _ _ _ f hf _ _ _

#print axioms disjoint_covariance_local
#print axioms disjoint_mean_exchange
end OMA.MultinomialSharedSteps

namespace OMA.MultinomialSharedSteps

open OMA.MultinomialDiscreteFourier MeasureTheory

theorem pairCov_comm (E : (ℤ × ℤ → ℝ) →ₗ[ℝ] ℝ) (f g : ℤ × ℤ → ℝ) :
    pairCov E f g = pairCov E g f := by rw [pairCov,pairCov,mul_comm f g,mul_comm (E f) (E g)]

theorem disjoint_cov_exchange (p : ℝ) (N : ℕ) (f : ℤ × ℤ → ℝ) (g : ℝ → ℤ × ℤ → ℝ)
    (hg : ∀ x, Continuous (fun t => g t x)) (l r : ℝ) :
    (∫ t : ℝ in l..r, pairCov (disjointMean p N) f (g t)) =
      pairCov (disjointMean p N) f (fun x => ∫ t : ℝ in l..r, g t x) := by
  have hm (x : ℤ × ℤ) : Continuous (fun t : ℝ => (f*g t) x) := continuous_const.mul (hg x)
  have hi := (disjoint_mean_continuous p N _ hm).intervalIntegrable (μ:=volume) l r
  have hc := (continuous_const.mul (disjoint_mean_continuous p N _ hg) :
    Continuous (fun t => disjointMean p N f * disjointMean p N (g t))).intervalIntegrable (μ:=volume) l r
  simp only [pairCov]
  change IntervalIntegrable (fun t => disjointMean p N f * disjointMean p N (g t)) volume l r at hc
  rw [intervalIntegral.integral_sub hi hc, intervalIntegral.integral_const_mul,
    disjoint_mean_exchange p N g hg, disjoint_mean_exchange p N _ hm]
  congr 1
  apply congrArg
  funext x
  exact intervalIntegral.integral_const_mul _ _

/-- Averaging the covariance of the two continuous Fourier kernels gives
the actual covariance of the separate absolute edge differences. -/
theorem average_kernel_cov (p : ℝ) (N : ℕ) :
    (∫ r : ℝ in -Real.pi..Real.pi, ∫ s : ℝ in -Real.pi..Real.pi,
      pairCov (disjointMean p N) (fun x => kernel x.1.natAbs r)
        (fun x => kernel x.2.natAbs s)) =
     (2*Real.pi)^2 * pairCov (disjointMean p N) (fun x => absZ x.1) (fun x => absZ x.2) := by
  let K (r : ℝ) (x : ℤ × ℤ) := kernel x.1.natAbs r
  let L (s : ℝ) (x : ℤ × ℤ) := kernel x.2.natAbs s
  have kInt (d : ℤ) : (∫ r : ℝ in -Real.pi..Real.pi, kernel d.natAbs r) = 2*Real.pi*absZ d := by
    rw [kernel_integral, Nat.cast_natAbs];rfl
  have right (r : ℝ) : (∫ s : ℝ in -Real.pi..Real.pi, pairCov (disjointMean p N) (K r) (L s)) =
      pairCov (disjointMean p N) ((2*Real.pi)•(fun x : ℤ × ℤ => absZ x.2)) (K r) := by
    rw [disjoint_cov_exchange p N (K r) L (fun _ => kernel_continuous _) _ _, pairCov_comm]
    congr 1
    funext x
    exact kInt x.2
  change (∫ r : ℝ in -Real.pi..Real.pi, ∫ s : ℝ in -Real.pi..Real.pi,
    pairCov (disjointMean p N) (K r) (L s)) = _
  simp_rw [right]
  rw [disjoint_cov_exchange p N _ K (fun _ => kernel_continuous _) _ _]
  have hleft : (fun x => ∫ r : ℝ in -Real.pi..Real.pi, K r x) =
      (2*Real.pi)•(fun x : ℤ × ℤ => absZ x.1) := funext (fun x => kInt x.1)
  rw [hleft,cov_scale,pairCov_comm (disjointMean p N) (fun x => absZ x.2),pow_two]

/-- Exact disjoint covariance as an ordinary three-dimensional integral. Here p=1/n
for n equally likely bins, and there are m+1 independent draws. -/
theorem disjoint_covariance_integral (p : ℝ) (m : ℕ) :
    (2*Real.pi)^2 * pairCov (disjointMean p (m+1)) (fun x => absZ x.1) (fun x => absZ x.2) =
    ∫ r : ℝ in -Real.pi..Real.pi, ∫ s : ℝ in -Real.pi..Real.pi,
      -4*p^2*((m+1:ℕ):ℝ)*∫ u : ℝ in 0..1, (1-2*p*(1-Real.cos r)-2*p*(1-Real.cos s)+
       u*((2*p*(1-Real.cos r))*(2*p*(1-Real.cos s))))^m := by
  have hfreq : ∀ᵐ t : ℝ, t ∈ Set.uIoc (-Real.pi) Real.pi → 1-Real.cos t ≠ 0 := by
    filter_upwards [volume.ae_ne (0:ℝ)] with t ht
    intro hm hc
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hm
    apply ht
    apply (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hm.1,Real.pi_pos])
      (by linarith [hm.2,Real.pi_pos])).mp
    linarith
  rw [←average_kernel_cov]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hfreq] with r hr
  intro hrmem
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hfreq] with s hs
  intro hsmem
  exact disjoint_covariance_local p r s m (hr hrmem) (hs hsmem)

#print axioms disjoint_covariance_integral
end OMA.MultinomialSharedSteps

/-! ## PoissonTailAlgebra -/

/-! Algebraic parts of the bivariate Fourier estimate in the proportional
occupancy regime. This module does not assert the original localization conjecture. -/

namespace MultinomialLinearMode.PoissonTail

/-- First correction in the shifted bivariate local probability. -/
noncomputable def correction (s : ℝ) : ℝ :=
  -6 * (s ^ 2 - 2 * s + 2) / ((2 - s) ^ 2 * (2 + s) ^ 3)

/-- Expression produced by Gaussian moments, with independent variances a and b. -/
noncomputable def gaussianMomentCorrection (s a b : ℝ) : ℝ :=
  a^2 * (31*s/64+1/32) + a*b*(1/16-5*s/32) - a/2 +
  b^2*(1/32-s/64) + s^2*(-15*a^3/128 + 3*a^2*b/64 - 3*a*b^2/128)

theorem gaussianMomentCorrection_eq {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    gaussianMomentCorrection s (2/(2+s)) (2/(2-s)) = correction s := by
  have hm : 2-s ≠ 0 := by linarith
  have hp : 2+s ≠ 0 := by linarith
  unfold gaussianMomentCorrection correction
  field_simp
  ring

theorem correction_le {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    correction s ≤ -(1/6 : ℝ) := by
  have h₂ : s^2 ≤ 1 := pow_le_one₀ hs hs'
  have h₃ : s^3 ≤ 1 := pow_le_one₀ hs hs'
  have hsign : 125*s^3+350*s^2-740*s-2648 ≤ 0 := by linarith
  have hprod := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (5*s-2)) hsign
  have hident : 3125*((2-s)^2*(2+s)^3) =
      110592 + (5*s-2)^2*(125*s^3+350*s^2-740*s-2648) := by ring
  have hden : (2-s)^2*(2+s)^3 ≤ 36 := by linarith
  have hm : 0 < 2-s := by linarith
  have hp : 0 < 2+s := by linarith
  unfold correction
  apply (div_le_iff₀ (show 0 < (2 - s) ^ 2 * (2 + s) ^ 3 by positivity)).mpr
  nlinarith [sq_nonneg (s-1)]

/-- Pointwise error from the exponential and cosine Taylor bounds. -/
theorem radialPolynomial (r : ℝ) :
    r^8/1152 + r^6/720 + (r+r^3/6)^4/24 + (r+r^3/6)*r^5/120 +
      r^4*(r+r^3/6)^2/48 =
    r^12/31104 + 7*r^10/5184 + 31*r^8/1920 + 7*r^6/120 + r^4/24 := by ring

theorem radialMomentBound :
    let moment := fun (j : ℕ) => (12/11 : ℝ)^(j+1) * 2^j * (j.factorial : ℝ)
    moment 6/31104 + 7*moment 5/5184 + 31*moment 4/1920 + 7*moment 3/120 + moment 2/24 < 26 := by
  norm_num [Nat.factorial]

theorem normalizedJointBound {s t p : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 400 ≤ t)
    (herror : |p - 1 - correction s / t| ≤ 27/t^2) :
    p ≤ 1 - (99/1000)/t := by
  have ht' : 0 < t := by linarith
  have h := (abs_le.mp herror).2
  have hcorr := correction_le hs hs'
  have hb : (27:ℝ)/t ≤ 27/400 := (div_le_iff₀ ht').2 (by linarith)
  have hrew : (27:ℝ)/t^2 = (27/t)/t := by ring
  rw [hrew] at h
  have hsum : (correction s + 27/t) / t ≤ (-(99/1000))/t :=
    div_le_div_of_nonneg_right (by linarith) ht'.le
  rw [add_div, neg_div] at hsum
  linarith


/-- Quadratic form of the interpolated bivariate walk. -/
def jumpNormSq (s u v : ℝ) := 2*u^2 + 2*s*u*v + 2*v^2

theorem jumpFormsSquared {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (u v : ℝ) :
    u^2 ≤ jumpNormSq s u v ∧ v^2 ≤ jumpNormSq s u v ∧
    (u+v)^2 ≤ jumpNormSq s u v := by
  unfold jumpNormSq
  have h₁ := mul_nonneg (sub_nonneg.mpr hs') (sq_nonneg u)
  have h₂ := mul_nonneg (sub_nonneg.mpr hs') (sq_nonneg v)
  have h₃ := mul_nonneg hs (sq_nonneg (u+v))
  have h₄ := mul_nonneg hs (sq_nonneg u)
  have h₅ := mul_nonneg hs (sq_nonneg v)
  have h₆ := mul_nonneg (sub_nonneg.mpr hs') (sq_nonneg (u-v))
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem secondJumpMoment (s u v : ℝ) :
    (1-s)*u^2 + (1-s)*v^2 + (-u)^2 + (-v)^2 + s*(u+v)^2 = jumpNormSq s u v := by
  unfold jumpNormSq
  ring

theorem thirdJumpMoment (s u v : ℝ) :
    (1-s)*u^3 + (1-s)*v^3 + (-u)^3 + (-v)^3 + s*(u+v)^3 = 3*s*u*v*(u+v) := by ring

theorem fourthJumpMoment (s u v : ℝ) :
    (1-s)*u^4 + (1-s)*v^4 + (-u)^4 + (-v)^4 + s*(u+v)^4 =
      (2-s)*(u^4+v^4)+s*(u+v)^4 := by ring

#print axioms jumpFormsSquared
#print axioms gaussianMomentCorrection_eq
#print axioms correction_le
#print axioms radialPolynomial
#print axioms radialMomentBound
#print axioms normalizedJointBound

end MultinomialLinearMode.PoissonTail

/-! ## ScalarTaylor -/

namespace MultinomialLinearMode.PoissonTail
open Real Set
set_option linter.unusedSimpArgs false

private lemma nonneg_via_deriv {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (h0 : f 0 = 0) (h : ∀ y : ℝ, 0 ≤ y → 0 ≤ deriv f y)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    hf.continuous.continuousOn hf.differentiableOn (fun y hy => h y (interior_subset hy))
  simpa [h0] using hm (show (0 : ℝ) ∈ Ici 0 by simp) (show x ∈ Ici 0 from hx) hx

private theorem remainder1 (y : ℝ) (hy : 0 ≤ y) : 0 ≤ y - sin y := by
  apply nonneg_via_deriv (f := fun y : ℝ => y - sin y) (by fun_prop) (by norm_num) _ hy
  intro x hx
  simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_sub, deriv_div_const,
    deriv_fun_pow, deriv_id'', deriv_const', Real.deriv_cos, Real.deriv_sin]
  nlinarith [Real.cos_le_one x]

private theorem remainder2 (y : ℝ) (hy : 0 ≤ y) : 0 ≤ cos y - 1 + y^2/2 := by
  apply nonneg_via_deriv (f := fun y : ℝ => cos y - 1 + y^2/2) (by fun_prop) (by norm_num) _ hy
  intro x hx
  simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_sub, deriv_div_const,
    deriv_fun_pow, deriv_id'', deriv_const', Real.deriv_cos, Real.deriv_sin]
  nlinarith [remainder1 x hx]

private theorem remainder3 (y : ℝ) (hy : 0 ≤ y) : 0 ≤ sin y - y + y^3/6 := by
  apply nonneg_via_deriv (f := fun y : ℝ => sin y - y + y^3/6) (by fun_prop) (by norm_num) _ hy
  intro x hx
  simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_sub, deriv_div_const,
    deriv_fun_pow, deriv_id'', deriv_const', Real.deriv_cos, Real.deriv_sin]
  nlinarith [remainder2 x hx]

private theorem remainder4 (y : ℝ) (hy : 0 ≤ y) : 0 ≤ 1 - y^2/2 + y^4/24 - cos y := by
  apply nonneg_via_deriv (f := fun y : ℝ => 1 - y^2/2 + y^4/24 - cos y) (by fun_prop) (by norm_num) _ hy
  intro x hx
  simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_sub, deriv_div_const,
    deriv_fun_pow, deriv_id'', deriv_const', Real.deriv_cos, Real.deriv_sin]
  nlinarith [remainder3 x hx]

private theorem remainder5 (y : ℝ) (hy : 0 ≤ y) : 0 ≤ y - y^3/6 + y^5/120 - sin y := by
  apply nonneg_via_deriv (f := fun y : ℝ => y - y^3/6 + y^5/120 - sin y) (by fun_prop) (by norm_num) _ hy
  intro x hx
  simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_sub, deriv_div_const,
    deriv_fun_pow, deriv_id'', deriv_const', Real.deriv_cos, Real.deriv_sin]
  nlinarith [remainder4 x hx]

private theorem remainder6 (y : ℝ) (hy : 0 ≤ y) : 0 ≤ cos y - 1 + y^2/2 - y^4/24 + y^6/720 := by
  apply nonneg_via_deriv (f := fun y : ℝ => cos y - 1 + y^2/2 - y^4/24 + y^6/720) (by fun_prop) (by norm_num) _ hy
  intro x hx
  simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_sub, deriv_div_const,
    deriv_fun_pow, deriv_id'', deriv_const', Real.deriv_cos, Real.deriv_sin]
  nlinarith [remainder5 x hx]

theorem globalCosTaylor (x : ℝ) :
    0 ≤ cos x - 1 + x^2/2 ∧
    cos x - 1 + x^2/2 ≤ x^4/24 ∧
    |cos x - 1 + x^2/2 - x^4/24| ≤ x^6/720 := by
  have aux (y : ℝ) (hy : 0 ≤ y) := And.intro (remainder2 y hy)
      (And.intro (remainder4 y hy) (remainder6 y hy))
  rcases le_total 0 x with hx|hx
  · obtain ⟨h2,h4,h6⟩ := aux x hx
    rw [abs_le]; exact ⟨h2, by linarith, by linarith, by nlinarith [sq_nonneg (x^3)]⟩
  · obtain ⟨h2,h4,h6⟩ := aux (-x) (by linarith)
    rw [cos_neg] at h2 h4 h6
    have h02 : (-x)^2 = x^2 := by ring
    have h04 : (-x)^4 = x^4 := by ring
    have h06 : (-x)^6 = x^6 := by ring
    simp only [h02, h04, h06] at h2 h4 h6
    rw [abs_le]; exact ⟨h2, by linarith, by linarith, by nlinarith [sq_nonneg (x^3)]⟩

theorem globalSinTaylor (x : ℝ) :
    |sin x - x| ≤ |x|^3 / 6 ∧
    |sin x - x + x^3/6| ≤ |x|^5/120 := by
  rcases le_total 0 x with hx|hx
  · have h1 := remainder1 x hx
    have h3 := remainder3 x hx
    have h5 := remainder5 x hx
    rw [abs_of_nonneg hx, abs_le, abs_le]
    constructor <;> constructor <;> nlinarith [pow_nonneg hx 3, pow_nonneg hx 5]
  · have h1 := remainder1 (-x) (by linarith)
    have h3 := remainder3 (-x) (by linarith)
    have h5 := remainder5 (-x) (by linarith)
    rw [abs_of_nonpos hx, abs_le, abs_le]
    simp only [sin_neg] at h1 h3 h5
    constructor <;> constructor <;> nlinarith [pow_nonneg (neg_nonneg.mpr hx) 3,
      pow_nonneg (neg_nonneg.mpr hx) 5]

theorem exp_sub_one_le_mul (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg x) (Real.exp_pos x).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  linarith

theorem exp_quadratic_remainder (x : ℝ) (hx : 0 ≤ x) :
    |Real.exp x - 1 - x| ≤ Real.exp x * (x^2/2) := by
  have h0 : 0 ≤ Real.exp x - 1 - x := by linarith [Real.add_one_le_exp x]
  rw [abs_of_nonneg h0]
  suffices h : 0 ≤ Real.exp x * (x^2/2) - Real.exp x + 1 + x by linarith
  apply nonneg_via_deriv
    (f := fun y : ℝ => Real.exp y * (y^2/2) - Real.exp y + 1 + y)
    (by fun_prop) (by norm_num) _ hx
  intro y hy
  simp (disch := fun_prop) only [deriv_fun_sub, deriv_fun_add, deriv_fun_mul,
    deriv_div_const, deriv_fun_pow, deriv_id'', deriv_const', Real.deriv_exp]
  nlinarith [exp_sub_one_le_mul y, mul_nonneg (Real.exp_pos y).le (sq_nonneg y)]

/-- Exponential and shifted-cosine remainder with independent error budgets. -/
theorem exp_cos_remainder {δ a ψ b D B η ζ : ℝ}
    (hδ : 0 ≤ δ) (hD : δ ≤ D) (hη : |δ-a| ≤ η)
    (hψ : |ψ| ≤ B) (hb : |b| ≤ B) (hζ : |ψ-b| ≤ ζ) :
    |Real.exp δ * Real.cos ψ - (1 + a - b^2/2)| ≤
      Real.exp δ * (D^2/2 + η + B^4/24 + B*ζ + D*B^2/2) := by
  have hB : 0 ≤ B := (abs_nonneg ψ).trans hψ
  have hD0 := hδ.trans hD
  have hη0 := (abs_nonneg _).trans hη
  have hζ0 := (abs_nonneg _).trans hζ
  have he := Real.one_le_exp hδ
  have he0 := (Real.exp_pos δ).le
  have he1 : |Real.exp δ-1| ≤ Real.exp δ * D := by
    rw [abs_of_nonneg (by linarith : 0 ≤ Real.exp δ-1)]
    exact (exp_sub_one_le_mul δ).trans (by nlinarith [mul_le_mul_of_nonneg_left hD he0])
  have hδ₂ := pow_le_pow_left₀ hδ hD 2
  have hψ₂ : ψ^2 ≤ B^2 := by simpa using pow_le_pow_left₀ (abs_nonneg ψ) hψ 2
  have hψ₄ : ψ^4 ≤ B^4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hψ₂) (show 0 ≤ B^2+ψ^2 by positivity)]
  obtain ⟨hc, hc', _⟩ := globalCosTaylor ψ
  have hc1 : |Real.cos ψ-1| ≤ B^2/2 := by
    rw [abs_of_nonpos (by linarith [Real.cos_le_one ψ])]
    linarith
  have hc2 : |Real.cos ψ-1+ψ^2/2| ≤ B^4/24 := by
    rw [abs_of_nonneg hc]; linarith
  have hdif : |b^2-ψ^2| ≤ ζ*(2*B) := by
    rw [show b^2-ψ^2=(ψ-b)*(-(ψ+b)) by ring, abs_mul, abs_neg]
    exact mul_le_mul hζ ((abs_add_le ψ b).trans (by linarith)) (abs_nonneg _) hζ0
  have hmix : |(Real.exp δ-1)*(Real.cos ψ-1)| ≤ (Real.exp δ*D)*(B^2/2) := by
    rw [abs_mul]
    exact mul_le_mul he1 hc1 (abs_nonneg _) (mul_nonneg he0 hD0)
  have hmain :
      |Real.exp δ * Real.cos ψ - (1 + a - b^2/2)| ≤
      |Real.exp δ-1-δ| + |δ-a| + |Real.cos ψ-1+ψ^2/2| + |(b^2-ψ^2)/2| +
      |(Real.exp δ-1)*(Real.cos ψ-1)| := by
    rw [show Real.exp δ * Real.cos ψ - (1+a-b^2/2) =
      (Real.exp δ-1-δ) + (δ-a) + (Real.cos ψ-1+ψ^2/2) + (b^2-ψ^2)/2 +
      (Real.exp δ-1)*(Real.cos ψ-1) by ring]
    grw [abs_add_le, abs_add_le, abs_add_le, abs_add_le]
  rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hmain
  have hηe := mul_le_mul_of_nonneg_right he hη0
  have hBe := mul_le_mul_of_nonneg_right he (show 0 ≤ B^4/24 by positivity)
  have hζe := mul_le_mul_of_nonneg_right he (mul_nonneg hB hζ0)
  have hexp := exp_quadratic_remainder δ hδ
  nlinarith [mul_le_mul_of_nonneg_left hδ₂ he0]

#print axioms globalCosTaylor
#print axioms globalSinTaylor
#print axioms exp_quadratic_remainder
#print axioms exp_cos_remainder

end MultinomialLinearMode.PoissonTail

/-! ## FiniteJumpTaylor -/

namespace MultinomialLinearMode.PoissonTail
open Real
open scoped BigOperators

variable {ι : Type*}

noncomputable def average (S : Finset ι) (w x : ι → ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ i ∈ S, w i * f (x i)

private lemma average_mono (S : Finset ι) {w x : ι → ℝ} (hw : ∀ i ∈ S, 0 ≤ w i)
    {f g : ℝ → ℝ} (h : ∀ y, f y ≤ g y) : average S w x f ≤ average S w x g :=
  Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (h _) (hw i hi))

private lemma absoluteAverage (S : Finset ι) {w x : ι → ℝ} (hw : ∀ i ∈ S, 0 ≤ w i)
    {f g : ℝ → ℝ} (h : ∀ y, |f y| ≤ g y) : |average S w x f| ≤ average S w x g := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [abs_mul, abs_of_nonneg (hw i hi)]
  exact mul_le_mul_of_nonneg_left (h _) (hw i hi)

private lemma average_sub (S : Finset ι) (w x : ι → ℝ) (f g : ℝ → ℝ) :
    average S w x f - average S w x g = average S w x (fun y => f y - g y) := by
  simp only [average, mul_sub, Finset.sum_sub_distrib]

/-- Taylor expansion of the normalized integrand of any finite-jump
compound-Poisson characteristic function with compensated drift. The square,
quartic, and higher error budgets retain their weighted moment values. -/
theorem finiteJumpExpansion (S : Finset ι) (w x : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i)
    (shift : ℝ) :
    let A := average S w x
    let δ := A (fun y => cos y - 1 + y^2/2)
    let a := A (fun y => y^4/24)
    let ψ := shift + A (fun y => sin y - y)
    let b := shift - A (fun y => y^3/6)
    let B := |shift| + A (fun y => |y|^3/6)
    |exp δ * cos ψ - (1 + a - b^2/2)| ≤ exp δ * (a^2/2 + A (fun y => y^6/720)
      + B^4/24 + B * A (fun y => |y|^5/120) + a * B^2/2) := by
  dsimp only
  apply exp_cos_remainder
  · exact Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (globalCosTaylor _).1)
  · exact average_mono S hw (fun y => (globalCosTaylor y).2.1)
  · rw [average_sub]
    exact absoluteAverage S hw (fun y => (globalCosTaylor y).2.2)
  · exact (abs_add_le _ _).trans (add_le_add le_rfl
      (absoluteAverage S hw (fun y => (globalSinTaylor y).1)))
  · rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_neg]
    apply absoluteAverage S hw
    intro y
    rw [abs_div, abs_pow, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 6)]
  · have hid :
        shift + average S w x (fun y => sin y - y) -
          (shift - average S w x (fun y => y^3/6)) =
        average S w x (fun y => sin y - y + y^3/6) := by
      simp only [average, mul_add, Finset.sum_add_distrib]
      ring
    rw [hid]
    exact absoluteAverage S hw (fun y => (globalSinTaylor y).2)

#print axioms finiteJumpExpansion
end MultinomialLinearMode.PoissonTail

/-! ## InnerBall -/

namespace MultinomialLinearMode.PoissonTail
open Real

theorem boundedJumpMoments {ι : Type*} (S : Finset ι) {w l : ι → ℝ} {r : ℝ}
    (hw : ∀ i ∈ S, 0 ≤ w i) (hl : ∀ i ∈ S, |l i| ≤ r)
    (hQ : ∑ i ∈ S, w i * (l i)^2 = r^2) (j : ℕ) :
    ∑ i ∈ S, w i * |l i|^(j+2) ≤ r^(j+2) := by
  calc
    _ ≤ ∑ i ∈ S, (w i * (l i)^2) * r^j := by
      apply Finset.sum_le_sum
      intro i hi
      have hp := pow_le_pow_left₀ (abs_nonneg (l i)) (hl i hi) j
      have hn : 0 ≤ w i * (l i)^2 := mul_nonneg (hw i hi) (sq_nonneg _)
      rw [pow_add, sq_abs]
      nlinarith [mul_le_mul_of_nonneg_left hp hn]
    _ = r^(j+2) := by rw [← Finset.sum_mul, hQ, pow_add]; ring

/-- Inner-ball Taylor residual, with square-root intensity h and elliptic
radius r. The assumptions on δ, b and ψ are the direct scalar Taylor
bounds for the real and imaginary parts of the compensated Fourier exponent. -/
theorem innerBallError {r h δ a ψ b : ℝ} (hr : 0 ≤ r) (hh : 0 < h) (hin : r ≤ h)
    (hδ : 0 ≤ δ) (hD : δ ≤ r^4/(24*h^2))
    (hη : |δ-a| ≤ r^6/(720*h^4))
    (hψ : |ψ| ≤ (r+r^3/6)/h) (hb : |b| ≤ (r+r^3/6)/h)
    (hζ : |ψ-b| ≤ r^5/(120*h^3)) :
    |exp δ*cos ψ - (1+a-b^2/2)| ≤ (exp (r^2/24) / h^4) *
      (r^8/1152+r^6/720+(r+r^3/6)^4/24+(r+r^3/6)*r^5/120+r^4*(r+r^3/6)^2/48) := by
  have hD' : δ ≤ r^2/24 := hD.trans (by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hin 2) (sq_nonneg r)])
  have bound := exp_cos_remainder hδ hD hη hψ hb hζ
  refine bound.trans ?_
  calc
    _ ≤ exp (r^2/24) * _ :=
      mul_le_mul_of_nonneg_right (exp_le_exp.mpr hD') (by positivity)
    _ = _ := by field_simp; ring

#print axioms boundedJumpMoments
#print axioms innerBallError
end MultinomialLinearMode.PoissonTail

/-! ## InnerWalk -/

namespace MultinomialLinearMode.PoissonTail
open Real
open scoped BigOperators
set_option maxHeartbeats 1000000

variable {ι : Type*}

private lemma scaledAbsoluteMoment (S : Finset ι) (w l : ι → ℝ) {h : ℝ}
    (hh : 0 < h) (k : ℕ) (c : ℝ) :
    average S (fun i => h^2*w i) (fun i => l i/h) (fun x => |x|^(k+2)/c) =
      (∑ i ∈ S, w i * |l i|^(k+2))/(c*h^k) := by
  unfold average
  rw [div_eq_mul_inv (∑ i ∈ S, w i*|l i|^(k+2)), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only
  rw [abs_div, abs_of_pos hh, div_pow, pow_add h]
  by_cases hc : c = 0
  · simp [hc]
  · field_simp <;> ring

/-- The inner-domain residual for a compensated finite collection of jumps,
after scaling frequencies by h. Both the restriction to the Fourier square
and Fourier inversion are separate from this pointwise result. -/
theorem innerWalkExpansion (S : Finset ι) (w l : ι → ℝ) {h r z : ℝ} (hh : 0 < h)
    (hr : 0 ≤ r) (hin : r ≤ h) (hz : |z| ≤ r)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hl : ∀ i ∈ S, |l i| ≤ r)
    (hQ : ∑ i ∈ S, w i * (l i)^2 = r^2) :
    let A := average S (fun i => h^2*w i) (fun i => l i/h)
    let ψ := z/h + A (fun x => sin x - x)
    let δ := A (fun x => cos x - 1 + x^2/2)
    let a := A (fun x => x^4/24)
    let b := z/h - A (fun x => x^3/6)
    |exp δ*cos ψ - (1+a-b^2/2)| ≤ (exp (r^2/24) / h^4) *
      (r^8/1152+r^6/720+(r+r^3/6)^4/24+(r+r^3/6)*r^5/120+r^4*(r+r^3/6)^2/48) := by
  let A := average S (fun i => h^2*w i) (fun i => l i/h)
  dsimp only
  have hwm (i) (hi : i ∈ S) : 0 ≤ h^2*w i := mul_nonneg (sq_nonneg _) (hw i hi)
  have hM (k : ℕ) {c : ℝ} (hc : 0 < c) :
      A (fun x => |x|^(k+2)/c) ≤ r^(k+2)/(c*h^k) := by
    exact (scaledAbsoluteMoment S w l hh k c).le.trans
      (div_le_div_of_nonneg_right (boundedJumpMoments S hw hl hQ k) (by positivity))
  have hmon {f g : ℝ → ℝ} (hfg : ∀ x, f x ≤ g x) : A f ≤ A g :=
    Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hfg _) (hwm i hi))
  have h4 (x : ℝ) : |x|^(2+2) = x^4 := by
    change |x|^(2*2) = x^(2*2)
    rw [pow_mul,pow_mul,sq_abs]
  have h6 (x : ℝ) : |x|^(4+2) = x^6 := by
    change |x|^(2*3) = x^(2*3)
    rw [pow_mul,pow_mul,sq_abs]
  have ha : A (fun x => x^4/24) ≤ r^4/(24*h^2) := by
    simpa only [h4] using (hM 2 (c:=24) (by norm_num))
  have hη : A (fun x => x^6/720) ≤ r^6/(720*h^4) := by
    simpa only [h6] using (hM 4 (c:=720) (by norm_num))
  have hζ : A (fun x => |x|^5/120) ≤ r^5/(120*h^3) := hM 3 (by norm_num)
  have hB : |z/h| + A (fun x => |x|^3/6) ≤ (r+r^3/6)/h := by
    have hm := hM 1 (c:=6) (by norm_num)
    rw [abs_div, abs_of_pos hh]
    have hz' := div_le_div_of_nonneg_right hz hh.le
    have hid : (r+r^3/6)/h=r/h+r^3/(6*h^1) := by ring
    rw [hid]
    exact add_le_add hz' hm
  have hpos {f : ℝ → ℝ} (hf : ∀ y, 0 ≤ f y) : 0 ≤ A f :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hwm i hi) (hf _))
  have hA0 : 0 ≤ A (fun x => x^4/24) := hpos (fun x => by positivity)
  have hB0 : 0 ≤ |z/h|+A (fun x => |x|^3/6) := add_nonneg (abs_nonneg _) (hpos (fun _ => by positivity))
  have hζ0 : 0 ≤ A (fun x => |x|^5/120) := hpos (fun _ => by positivity)
  have hη0 : 0 ≤ A (fun x => x^6/720) := hpos (fun _ => by positivity)
  have hδ := hmon (fun x => (globalCosTaylor x).2.1)
  have hδ' : A (fun y => cos y - 1 + y^2/2) ≤ r^2/24 := (hδ.trans ha).trans (by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hin 2) (sq_nonneg r)])
  have hfinite := finiteJumpExpansion S (fun i => h^2*w i) (fun i => l i/h) hwm (z/h)
  dsimp only at hfinite
  refine hfinite.trans ?_
  calc
    _ ≤ exp (r^2/24)*((r^4/(24*h^2))^2/2 + r^6/(720*h^4) +
        ((r+r^3/6)/h)^4/24 + ((r+r^3/6)/h)*(r^5/(120*h^3)) +
        (r^4/(24*h^2))*((r+r^3/6)/h)^2/2) := by
      gcongr
    _ = _ := by field_simp; ring

#print axioms innerWalkExpansion
end MultinomialLinearMode.PoissonTail

/-! ## GaussianTails -/

namespace MultinomialLinearMode.PoissonTail
open MeasureTheory Real Set
open scoped BigOperators

/-- Radial Gaussian moments after absorbing the harmless growth factor
of the Fourier Taylor bound into the Gaussian density. -/
theorem radialGaussianMoment (b : ℝ) (hb : 0 < b) (j : ℕ) :
    (∫ x in Ioi (0:ℝ), x^(2*j+1) * exp (-b*x^2)) =
      (b⁻¹)^(j+1) * (1/2) * j.factorial := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := ((2*j+1:ℕ) : ℝ))
      (b := b) (by norm_num) (by exact lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0) (Nat.cast_nonneg _)) hb
  have h₁ : (((2*j+1:ℕ):ℝ)+1)/2 = (j:ℝ)+1 := by push_cast; ring
  have h₂ : -(((2*j+1:ℕ):ℝ)+1)/2 = -((j+1:ℕ):ℝ) := by push_cast; ring
  rw [h₁, h₂, Real.Gamma_nat_eq_factorial, Real.rpow_neg hb.le,
    Real.rpow_natCast, ← inv_pow] at h
  simp_rw [Real.rpow_natCast] at h
  simpa using h

theorem radialMomentSum (S : Finset ℕ) (c : ℕ → ℝ) {b : ℝ} (hb : 0 < b) :
    (∫ x in Ioi (0:ℝ), (∑ j ∈ S, c j * x^(2*j+1)) * exp (-b*x^2)) =
      ∑ j ∈ S, c j * ((b⁻¹)^(j+1) * (1/2) * j.factorial) := by
  simp only [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · simp only [integral_const_mul, radialGaussianMoment _ hb, mul_assoc]
  · intro j hj
    apply Integrable.const_mul
    have h := integrableOn_rpow_mul_exp_neg_mul_sq hb
      (lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0) (Nat.cast_nonneg (2*j+1)))
    simp_rw [Real.rpow_natCast] at h
    exact h

/-- Integrated Taylor error coefficient, including the Rayleigh radial weight. -/
theorem radialTaylorIntegral :
    (∫ r in Ioi (0:ℝ), r * exp (-(11/24)*r^2) *
      (r^12/31104 + 7*r^10/5184 + 31*r^8/1920 + 7*r^6/120 + r^4/24)) < 26 := by
  let S : Finset ℕ := {2,3,4,5,6}
  let c : ℕ → ℝ := fun j => match j with
    | 2 => 1/24
    | 3 => 7/120
    | 4 => 31/1920
    | 5 => 7/5184
    | 6 => 1/31104
    | _ => 0
  have h := radialMomentSum S c (b := 11/24) (by norm_num)
  calc
    _ = ∫ r in Ioi (0:ℝ), (∑ j ∈ S, c j * r^(2*j+1)) * exp (-(11/24)*r^2) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r _
      norm_num [S, c, Finset.sum_insert] <;> ring
    _ = _ := h
    _ < _ := by norm_num [S, c, Finset.sum_insert, Nat.factorial]

/-- Weighted Markov bound using a higher radial moment. -/
theorem radialTailMoment {t b : ℝ} (ht : 0 < t) (hb : 0 < b) (j m : ℕ) :
    t^m * (∫ r in Ioi (sqrt t), r^(2*j+1) * exp (-b*r^2)) ≤
      (b⁻¹)^(j+m+1) * (1/2) * (j+m).factorial := by
  have hsub : Ioi (sqrt t) ⊆ Ioi (0:ℝ) := Ioi_subset_Ioi (sqrt_nonneg _)
  have hi (j : ℕ) : IntegrableOn (fun r : ℝ => r^(2*j+1) * exp (-b*r^2))
      (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_sq hb
      (lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0) (Nat.cast_nonneg (2*j+1)))
    simp_rw [Real.rpow_natCast] at h
    exact h
  have hp (r : ℝ) (hr : r ∈ Ioi (sqrt t)) : t^m * (r^(2*j+1)*exp (-b*r^2)) ≤
      r^(2*(j+m)+1)*exp (-b*r^2) := by
    have hr₀ : 0 ≤ r := le_trans (sqrt_nonneg t) (le_of_lt hr)
    have htsq : t ≤ r^2 := by
      calc
        t = (sqrt t)^2 := (sq_sqrt ht.le).symm
        _ ≤ r^2 := pow_le_pow_left₀ (sqrt_nonneg t) (le_of_lt hr) 2
    have hprod := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le htsq m)
      (show 0 ≤ r^(2*j+1)*exp (-b*r^2) by positivity)
    refine hprod.trans_eq ?_
    rw [← mul_assoc, ← pow_mul, ← pow_add, show 2*m+(2*j+1) = 2*(j+m)+1 by omega]
  rw [← integral_const_mul, ← radialGaussianMoment b hb (j+m)]
  refine (setIntegral_mono_on (((hi j).mono_set hsub).const_mul _) ((hi (j+m)).mono_set hsub)
      measurableSet_Ioi hp).trans ?_
  apply setIntegral_mono_set (hi (j+m)) _ (Filter.Eventually.of_forall hsub)
  change ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ r^(2*(j+m)+1) * exp (-b*r^2)
  rw [ae_restrict_iff' measurableSet_Ioi]
  exact Filter.Eventually.of_forall (fun r hr => by
    have hr₀ : 0 ≤ r := le_of_lt hr
    positivity)

theorem actualFourierTailIntegral {t : ℝ} (ht : 400 ≤ t) :
    (∫ r in Ioi (sqrt t), r * exp (-(1/15)*r^2)) < 1/(2*t^2) := by
  have ht₀ : 0 < t := by linarith
  have h := radialTailMoment ht₀ (b := 1/15) (by norm_num) 0 8
  norm_num [Nat.factorial] at h
  have h₆ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 400) ht 6
  have hbig : (2:ℝ) * (15^9/2 * 40320) < t^6 := by norm_num at h₆ ⊢; linarith
  apply (lt_div_iff₀ (by positivity)).2
  by_contra! hbad
  have hmul := mul_le_mul_of_nonneg_right hbad (pow_nonneg ht₀.le 6)
  simp only [neg_mul] at *
  nlinarith

theorem gaussianComparisonTail {t : ℝ} (ht : 400 ≤ t) :
    (∫ r in Ioi (sqrt t), r^7 * exp (-(1/2)*r^2)) < 1/(2*t^2) := by
  have ht₀ : 0 < t := by linarith
  have h := radialTailMoment ht₀ (b := 1/2) (by norm_num) 3 8
  norm_num [Nat.factorial] at h
  have h₆ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 400) ht 6
  have hbig : (2:ℝ) * (2^12/2 * 39916800) < t^6 := by norm_num at h₆ ⊢; linarith
  apply (lt_div_iff₀ (by positivity)).2
  by_contra! hbad
  have hmul := mul_le_mul_of_nonneg_right hbad (pow_nonneg ht₀.le 6)
  simp only [neg_mul] at *
  nlinarith

#print axioms gaussianComparisonTail
#print axioms radialTailMoment
#print axioms actualFourierTailIntegral

#print axioms radialTaylorIntegral
#print axioms radialGaussianMoment
end MultinomialLinearMode.PoissonTail

/-! ## PlanarDamping -/

namespace MultinomialLinearMode.PoissonTail
open Real

theorem axialDamping {x : ℝ} (hx : |x| ≤ π) : cos x - 1 ≤ -x^2/5 := by
  have hπ : π^2 ≤ 10 := by
    have h := pow_le_pow_left₀ pi_pos.le pi_lt_d2.le 2
    norm_num at h
    linarith
  have h' : (1/5:ℝ) ≤ 2/π^2 := (le_div_iff₀ (by positivity)).2 (by linarith)
  nlinarith [cos_le_one_sub_mul_cos_sq hx, mul_le_mul_of_nonneg_right h' (sq_nonneg x)]

/-- Uniform decay of the actual two-dimensional Poisson characteristic
function over the full square of unscaled frequencies. -/
theorem planarDamping {u v s t : ℝ} (hu : |u| ≤ π) (hv : |v| ≤ π)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) :
    exp (t * ((2-s)*(cos u-1 + (cos v-1)) + s*(cos (u+v)-1))) ≤
      exp (-t*(2*u^2+2*s*u*v+2*v^2)/15) := by
  have ha := axialDamping hu
  have hb := axialDamping hv
  have hc := mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr (cos_le_one (u+v)))
  have hminor : 0 ≤ (1-s)*(u^2+v^2) + s*(u-v)^2 :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hs') (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (mul_nonneg hs (sq_nonneg _))
  have hd := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1-s by linarith)
    (show cos u-1+(cos v-1) ≤ 0 by linarith [cos_le_one u,cos_le_one v])
  have h : (2-s)*(cos u-1+(cos v-1))+s*(cos (u+v)-1) ≤
      -(2*u^2+2*s*u*v+2*v^2)/15 := by nlinarith
  exact exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left h ht])

#print axioms planarDamping
end MultinomialLinearMode.PoissonTail

/-! ## FiveJumpSymbol -/

namespace BanicFourier

theorem complex_power_difference {a b : ℂ} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r)
    (m : ℕ) : ‖a^(m+1) - b^(m+1)‖ ≤ (m+1 : ℕ)*r^m*‖a-b‖ := by
  have hr : 0 ≤ r := (norm_nonneg _).trans ha
  induction m with
  | zero => simp
  | succ m ih =>
    have h : a^(m+1+1)-b^(m+1+1) = a*(a^(m+1)-b^(m+1)) + b^(m+1)*(a-b) := by ring
    rw [h]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    have h1 := mul_le_mul ha ih (norm_nonneg _) hr
    have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg b) hb (m+1)) (norm_nonneg (a-b))
    refine (add_le_add h1 h2).trans ?_
    push_cast
    rw [pow_succ]
    ring_nf
    rfl

theorem complex_power_one {b : ℂ} (hb : ‖b‖ ≤ 1) (k : ℕ) :
    ‖1-b^k‖ ≤ k*‖1-b‖ := by
  cases k with
  | zero => simp
  | succ k => simpa using complex_power_difference (a:=1) (b:=b) (r:=1) (by simp) hb k

theorem complex_damp {z : ℂ} (hz : ‖z‖^2 ≤ -z.re) :
    ‖1+z‖ ≤ Real.exp (z.re/2) ∧ ‖Complex.exp z‖ ≤ Real.exp (z.re/2) ∧ ‖z‖ ≤ 1 := by
  have hRe : z.re ≤ 0 := by nlinarith [sq_nonneg ‖z‖]
  have hn : ‖1+z‖^2 = 1 + 2*z.re + ‖z‖^2 := by
    rw [Complex.sq_norm, Complex.normSq_add,Complex.sq_norm]; simp; ring
  have he : (Real.exp (z.re/2))^2 = Real.exp z.re := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast; ring
  refine ⟨?_,?_,?_⟩
  · nlinarith [Real.add_one_le_exp z.re,Real.exp_pos (z.re/2)]
  · rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (by linarith)
  · have habs : -z.re ≤ ‖z‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm z)
    nlinarith [norm_nonneg z]

theorem deleted_power_compare {N k : ℕ} (hN : 6 ≤ N) (hk : k ≤ 2)
    (z : ℂ) (hz : ‖z‖^2 ≤ -z.re) :
    ‖(1+z)^(N-k) - Complex.exp ((N:ℂ)*z)‖ ≤
      Real.exp (N*z.re/4) * (N*‖z‖^2 + 4*‖z‖) := by
  obtain ⟨hm,hb,hs⟩ := complex_damp hz
  let b := Complex.exp z
  let r := Real.exp (z.re/2)
  let d := N-k-1
  have hdk : d+1 = N-k := by dsimp [d]; omega
  have hsplit : d+1+k=N := by dsimp [d]; omega
  have hN' : (6:ℝ) ≤ N := by exact_mod_cast hN
  have hkd : (k:ℝ) ≤ 2 := by exact_mod_cast hk
  have hD : (d:ℝ) + 1 + k = N := by exact_mod_cast hsplit
  have hRe : z.re ≤ 0 := by nlinarith [sq_nonneg ‖z‖]
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hr1 : r ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hrpow : r^d ≤ Real.exp (N*z.re/4) := by
    dsimp [r]
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    have hc : (N:ℝ)/2 ≤ d := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (neg_nonneg.mpr hRe)]
  have hbpow : ‖b^(d+1)‖ ≤ Real.exp (N*z.re/4) := by
    rw [norm_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) hb _).trans ?_
    rw [pow_succ]
    exact (mul_le_of_le_one_right (pow_nonneg hr0 _) hr1).trans hrpow
  have hgap : ‖(1+z)-b‖ ≤ ‖z‖^2 := by
    rw [norm_sub_rev]
    convert Complex.norm_exp_sub_one_sub_id_le hs using 1
    congr 1; dsimp [b]; ring
  have hlin : ‖1-b‖ ≤ 2*‖z‖ := by
    rw [norm_sub_rev]; exact Complex.norm_exp_sub_one_le hs
  have e : b^(d+1)-b^N = b^(d+1)*(1-b^k) := by
    conv_lhs => rhs; rw [← hsplit,pow_add]
    ring
  calc
    _ = ‖(1+z)^(d+1)-b^N‖ := by rw [hdk,Complex.exp_nat_mul]
    _ ≤ ‖(1+z)^(d+1)-b^(d+1)‖ + ‖b^(d+1)-b^N‖ := by
      simpa only [dist_eq_norm] using dist_triangle ((1+z)^(d+1)) (b^(d+1)) (b^N) 
    _ ≤ (((d+1:ℕ):ℝ) * r^d * ‖(1+z)-b‖) +
          ‖b^(d+1)‖ * (k*‖1-b‖) := by
      apply add_le_add (complex_power_difference hm hb _)
      rw [e,norm_mul]
      exact mul_le_mul_of_nonneg_left (complex_power_one (hb.trans hr1) _) (norm_nonneg _)
    _ ≤ ((N:ℝ)*Real.exp (N*z.re/4)*‖z‖^2) +
          Real.exp (N*z.re/4) * (2*(2*‖z‖)) := by
      apply add_le_add
      · apply mul_le_mul _ hgap (norm_nonneg _) (by positivity)
        apply mul_le_mul _ hrpow (pow_nonneg hr0 _) (by positivity)
        push_cast; linarith [Nat.cast_nonneg (α:=ℝ) k]
      · exact mul_le_mul hbpow (mul_le_mul hkd hlin (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
    _ = _ := by ring
theorem scaled_compare {N k : ℕ} (hN : 6 ≤ N) (hk : k ≤ 2) (z : ℂ) (u v : ℝ)
    (h₁ : ‖z‖^2 ≤ -z.re) (h₂ : N*z.re ≤ -u) (h₃ : N*‖z‖ ≤ v) :
    ‖(1+z)^(N-k) - Complex.exp ((N:ℂ)*z)‖ ≤
      Real.exp (-u/4) / N * (v^2 + 4*v) := by
  have hpos : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hv : 0 ≤ v := (mul_nonneg hpos.le (norm_nonneg _)).trans h₃
  have hp : (N:ℝ)*‖z‖^2 + 4*‖z‖ ≤ (v^2+4*v)/N := by
    apply (le_div_iff₀ hpos).mpr
    nlinarith [sq_le_sq' (by nlinarith [norm_nonneg z, mul_nonneg hpos.le (norm_nonneg z)] : -v ≤ (N:ℝ)*‖z‖) h₃]
  calc
    _ ≤ _ := deleted_power_compare hN hk z h₁
    _ ≤ Real.exp (-u/4) * ((v^2+4*v)/N) := mul_le_mul
        (Real.exp_le_exp.mpr (by linarith)) hp (by positivity) (Real.exp_nonneg _)
    _ = _ := by ring
#print axioms deleted_power_compare
#print axioms scaled_compare
end BanicFourier

namespace BanicFourier
open scoped BigOperators
noncomputable section
private def jump (t : ℝ) : ℂ := Complex.exp ((t:ℂ)*Complex.I)-1
private theorem jump_re (t : ℝ) : (jump t).re = Real.cos t-1 := by
  simp [jump,Complex.exp_mul_I,Complex.cos_ofReal_re,Complex.sin_ofReal_re]
private theorem jump_norm (t : ℝ) : ‖jump t‖^2 = -2*(jump t).re := by
  rw [jump_re,Complex.sq_norm]
  simp [jump,Complex.normSq_apply,Complex.exp_mul_I,Complex.cos_ofReal_re,Complex.sin_ofReal_re]
  nlinarith [Real.sin_sq_add_cos_sq t]
private theorem jump_taylor (t : ℝ) : ‖jump t-(t:ℂ)*Complex.I‖ ≤ 3*t^2 := by
  have ht : ‖(t:ℂ)*Complex.I‖ = |t| := by simp
  by_cases h : |t| ≤ 1
  · have hh := Complex.norm_exp_sub_one_sub_id_le (x:=(t:ℂ)*Complex.I) (ht.trans_le h)
    change ‖jump t-(t:ℂ)*Complex.I‖ ≤ _ at hh
    rw [ht, sq_abs] at hh
    nlinarith [sq_nonneg t]
  · have hx : ‖jump t‖ ≤ 2 := by
      have := norm_sub_le (Complex.exp ((t:ℂ)*Complex.I)) 1
      norm_num [jump] at this ⊢
      exact this
    have hw := norm_sub_le (jump t) ((t:ℂ)*Complex.I)
    rw [ht] at hw
    nlinarith [mul_nonneg (show 0 ≤ |t|-1 by linarith) (show 0 ≤ |t|+2 by positivity),sq_abs t]

private def symbol {ι : Type*} [Fintype ι] (w θ : ι → ℝ) : ℂ := ∑ i, (w i : ℂ) * jump (θ i)

private theorem symbol_dissipation {ι : Type*} [Fintype ι] (w θ : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ‖symbol w θ‖^2 ≤ (∑ i, w i)*(-2*(symbol w θ).re) := by
  have h1 : ‖symbol w θ‖ ≤ ∑ i, w i*‖jump (θ i)‖ := by
    unfold symbol
    simpa [norm_mul,Real.norm_eq_abs,abs_of_nonneg,hw] using
      norm_sum_le (Finset.univ : Finset ι) (fun i => (w i : ℂ)*jump (θ i))
  have h2 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (r:=fun i => w i*‖jump (θ i)‖)
    (f:=w) (g:=fun i => w i*‖jump (θ i)‖^2) Finset.univ (fun i _ => hw i)
    (fun i _ => mul_nonneg (hw i) (sq_nonneg _)) (fun i _ => by ring_nf; rfl)
  refine ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2).trans_eq ?_
  congr 1
  rw [symbol, Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [jump_norm]
  simp [Complex.mul_re]
  ring

private theorem symbol_size {ι : Type*} [Fintype ι] (w θ : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h0 : ∑ i, w i*θ i=0) : ‖symbol w θ‖ ≤ 3*∑ i,w i*(θ i)^2 := by
  have hzero : ∑ i,(w i : ℂ)*((θ i:ℂ)*Complex.I)=0 := by
    simp_rw [← mul_assoc,← Complex.ofReal_mul]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum,h0]; simp
  have eq : symbol w θ = ∑ i,(w i : ℂ)*(jump (θ i)-(θ i:ℂ)*Complex.I) := by
    simp only [mul_sub,Finset.sum_sub_distrib,hzero,sub_zero,symbol]
  rw [eq, Finset.mul_sum]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [norm_mul]
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw _)]
  have := mul_le_mul_of_nonneg_left (jump_taylor (θ i)) (hw i)
  linarith

private def weights (s : ℝ) : Fin 5 → ℝ := ![1-s,1-s,1,1,s]
private def phases (u v : ℝ) : Fin 5 → ℝ := ![u,v,-u,-v,u+v]
def fiveJumpSymbol (s u v : ℝ) : ℂ := symbol (weights s) (phases u v)

theorem fiveJump_bounds (s u v : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hu : |u| ≤ Real.pi) (hv : |v| ≤ Real.pi) :
    ‖fiveJumpSymbol s u v‖^2 ≤ 8*(-(fiveJumpSymbol s u v).re) ∧
    (fiveJumpSymbol s u v).re ≤ -(2/Real.pi^2)*(u^2+v^2) ∧
    ‖fiveJumpSymbol s u v‖ ≤ 9*(u^2+v^2) := by
  have hw (i) : 0 ≤ weights s i := by fin_cases i <;> simp [weights] <;> linarith
  have hsum : ∑ i, weights s i = 4-s := by simp [weights,Fin.sum_univ_succ]; ring
  have hzero : ∑ i, weights s i*phases u v i=0 := by simp [weights,phases,Fin.sum_univ_succ]; ring
  have h2 : (∑ i, weights s i*(phases u v i)^2) ≤ 3*(u^2+v^2) := by
    simp [weights,phases,Fin.sum_univ_succ]
    nlinarith [mul_nonneg hs0 (sq_nonneg (u-v)),mul_nonneg (sub_nonneg.mpr hs1) (sq_nonneg u),
       mul_nonneg (sub_nonneg.mpr hs1) (sq_nonneg v)]
  have hcos : (fiveJumpSymbol s u v).re ≤ -(2/Real.pi^2)*(u^2+v^2) := by
    simp [fiveJumpSymbol,symbol,weights,phases,Fin.sum_univ_succ,Complex.mul_re,jump_re]
    nlinarith [Real.cos_le_one_sub_mul_cos_sq hu,Real.cos_le_one_sub_mul_cos_sq hv,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs1) (sub_nonpos.mpr (Real.cos_le_one u)),
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs1) (sub_nonpos.mpr (Real.cos_le_one v)),
      mul_nonpos_of_nonneg_of_nonpos hs0 (sub_nonpos.mpr (Real.cos_le_one (u+v)))]
  have hneg : (fiveJumpSymbol s u v).re ≤ 0 := hcos.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity))
  refine ⟨?_,hcos,?_⟩
  · have h := symbol_dissipation (weights s) (phases u v) hw
    rw [hsum] at h
    change ‖fiveJumpSymbol s u v‖^2 ≤ (4-s)*(-2*(fiveJumpSymbol s u v).re) at h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hs0 hneg]
  · exact (symbol_size _ _ hw hzero).trans (by linarith)

/-- On the entire Fourier square, uniformly in the shared-bin interpolation,
including deletion of either of the first two observations. -/
theorem fiveJump_characteristic_compare {N n k : ℕ} (hN : 6 ≤ N) (hn : 16 ≤ n)
    (hk : k ≤ 2) (s u v : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hu : |u| ≤ Real.pi) (hv : |v| ≤ Real.pi) :
    let J := fiveJumpSymbol s u v
    let z := J / (n:ℂ)
    let W := ((N:ℝ)/n)*(u^2+v^2)
    ‖(1+z)^(N-k) - Complex.exp ((N:ℂ)*z)‖ ≤
      Real.exp (-(2/Real.pi^2)*W/4) / N * ((9*W)^2 + 4*(9*W)) := by
  let J := fiveJumpSymbol s u v
  let z := J/(n:ℂ)
  let W := ((N:ℝ)/n)*(u^2+v^2)
  have hn' : (16:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ)<n := by linarith
  have hNn : 0 ≤ (N:ℝ)/n := by positivity
  have hre : z.re = J.re/(n:ℝ) := by
    change (J / ((n:ℝ):ℂ)).re = _
    rw [Complex.div_ofReal_re]
  have hnorm : ‖z‖ = ‖J‖/(n:ℝ) := by simp [z]
  obtain ⟨h1,h2,h3⟩ := fiveJump_bounds s u v hs0 hs1 hu hv
  change ‖J‖^2 ≤ 8*(-J.re) at h1
  change J.re ≤ -(2/Real.pi^2)*(u^2+v^2) at h2
  change ‖J‖ ≤ 9*(u^2+v^2) at h3
  have hj : J.re ≤ 0 := by nlinarith [sq_nonneg ‖J‖]
  have hz : ‖z‖^2 ≤ -z.re := by
    rw [hnorm,hre, div_pow, ← neg_div]
    have ha : ‖J‖^2 ≤ -J.re*n :=
      h1.trans (by nlinarith [mul_nonneg (neg_nonneg.mpr hj) (show 0 ≤ (n:ℝ)-8 by linarith)])
    calc
      _ ≤ (-J.re*n)/(n:ℝ)^2 := div_le_div_of_nonneg_right ha (sq_nonneg _)
      _ = _ := by field_simp
  have hReW : N*z.re ≤ -((2/Real.pi^2)*W) := by
    rw [hre]; dsimp [W]
    calc
      _ = ((N:ℝ)/n)*J.re := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hNn
      _ = _ := by ring
  have hAbsW : N*‖z‖ ≤ 9*W := by
    rw [hnorm]; dsimp [W]
    calc
      _ = ((N:ℝ)/n)*‖J‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hNn
      _ = _ := by ring
  simpa only [neg_mul] using scaled_compare hN hk z ((2/Real.pi^2)*W) (9*W) hz hReW hAbsW
#print axioms fiveJump_characteristic_compare
end
end BanicFourier

/-! ## FiveJumpIntegral -/

namespace BanicFourier
open MeasureTheory Set Real
noncomputable section

theorem absorb_quadratic (a w : ℝ) (ha : 0 < a) (hw : 0 ≤ w) :
    exp (-2*a*w) * ((9*w)^2 + 4*(9*w)) ≤ (162/a^2+36/a) * exp (-a*w) := by
  have h₁ := Real.pow_div_factorial_le_exp (a*w) (mul_nonneg ha.le hw) 1
  have h₂ := Real.pow_div_factorial_le_exp (a*w) (mul_nonneg ha.le hw) 2
  norm_num at h₁ h₂
  have hw1 : w ≤ exp (a*w)/a := (le_div_iff₀ ha).2 (by linarith)
  have hw2 : w^2 ≤ (2*exp (a*w))/a^2 := (le_div_iff₀ (sq_pos_of_pos ha)).2 (by nlinarith)
  have hpoly : (9*w)^2+4*(9*w) ≤ (162/a^2+36/a)*exp (a*w) := by
    calc
      _ = 81*w^2+36*w := by ring
      _ ≤ 81*((2*exp (a*w))/a^2) + 36*(exp (a*w)/a) := by linarith only [hw1,hw2]
      _ = _ := by ring
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hpoly (exp_nonneg _)
    _ = (162/a^2+36/a)*(exp (-2*a*w)*exp (a*w)) := by ring
    _ = _ := by rw [← exp_add]; congr 2; ring

/-- Lebesgue integral error for any bounded Fourier test factor on the full two-dimensional
torus. The extra inverse intensity comes from the two-dimensional Gaussian integral. -/
theorem fiveJump_integrated_compare {N n k : ℕ} (hN : 6 ≤ N) (hn : 16 ≤ n)
    (hk : k ≤ 2) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (q : ℝ × ℝ → ℂ) (hq : ∀ p, ‖q p‖ ≤ 1) :
    let density := (N:ℝ)/n
    let a : ℝ := 1/(4*Real.pi^2)
    let B := (Icc (-Real.pi) Real.pi) ×ˢ (Icc (-Real.pi) Real.pi)
    let z := fun p : ℝ × ℝ => fiveJumpSymbol s p.1 p.2 / (n:ℂ)
    ‖∫ p in B, q p * ((1+z p)^(N-k) - Complex.exp ((N:ℂ)*z p))‖ ≤
        ((162/a^2+36/a)*Real.pi/a)/(N*density) := by
  let L : ℝ := (N:ℝ)/n
  let a : ℝ := 1/(4*Real.pi^2)
  let B := (Icc (-Real.pi) Real.pi) ×ˢ (Icc (-Real.pi) Real.pi)
  let z := fun p : ℝ × ℝ => fiveJumpSymbol s p.1 p.2/(n:ℂ)
  let E := fun p : ℝ × ℝ => q p*((1+z p)^(N-k)-Complex.exp ((N:ℂ)*z p))
  let C : ℝ := (162/a^2+36/a)/N
  have hpN : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hpn : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have ha : 0<a := by dsimp [a]; positivity
  have hL : 0<L := div_pos hpN hpn
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let g := fun x : ℝ => exp (-(a*L)*x^2)
  have hg : Integrable g := integrable_exp_neg_mul_sq (mul_pos ha hL)
  have hg2 : Integrable (fun p : ℝ × ℝ => C*(g p.1*g p.2)) :=
    (hg.mul_prod hg).const_mul C
  have hpoint (p : ℝ × ℝ) (hp : p∈B) : ‖E p‖ ≤ C*(g p.1*g p.2) := by
    have hu : |p.1| ≤ Real.pi := abs_le.mpr hp.1
    have hv : |p.2| ≤ Real.pi := abs_le.mpr hp.2
    let W := L*(p.1^2 + p.2^2)
    have hW : 0 ≤ W := mul_nonneg hL.le (by positivity)
    have hraw := fiveJump_characteristic_compare hN hn hk s p.1 p.2 hs0 hs1 hu hv
    have hc : -(2/Real.pi^2)*W/4 = -2*a*W := by dsimp [a]; ring
    change _ ≤ exp (-(2/Real.pi^2)*W/4) / N * ((9*W)^2+4*(9*W)) at hraw
    rw [hc] at hraw
    calc
      ‖E p‖ ≤ ‖(1+z p)^(N-k)-Complex.exp ((N:ℂ)*z p)‖ := by
          dsimp [E]
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (hq _)
      _ ≤ _ := hraw
      _ = (exp (-2*a*W)*((9*W)^2+4*(9*W))) / N := by ring
      _ ≤ ((162/a^2+36/a)*exp (-a*W))/N :=
        div_le_div_of_nonneg_right (absorb_quadratic _ _ ha hW) hpN.le
      _ = C*(g p.1*g p.2) := by
        dsimp [C,g]
        rw [← exp_add]
        have he : -a*W = -(a*L)*p.1^2 + -(a*L)*p.2^2 := by dsimp [W]; ring
        rw [he]; ring
  change ‖∫ p in B, E p‖ ≤ _
  have hm : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  calc
    _ ≤ ∫ p in B, C*(g p.1*g p.2) := norm_integral_le_of_norm_le hg2.integrableOn
        ((ae_restrict_iff' hm).mpr (Filter.Eventually.of_forall hpoint))
    _ ≤ ∫ p : ℝ × ℝ, C*(g p.1*g p.2) := setIntegral_le_integral hg2
        (Filter.Eventually.of_forall (fun p => mul_nonneg hC (mul_nonneg (exp_nonneg _) (exp_nonneg _))))
    _ = C*((∫ x : ℝ, g x)*(∫ x : ℝ, g x)) := by
      rw [integral_const_mul]
      rw [Measure.volume_eq_prod]
      rw [integral_prod_mul]
    _ = _ := by
      dsimp only [g]
      rw [integral_gaussian, ← sq, Real.sq_sqrt (by positivity)]
      change ((162/a^2+36/a)/N)*(Real.pi/(a*L)) = ((162/a^2+36/a)*Real.pi/a)/(N*L)
      ring
#print axioms fiveJump_integrated_compare
end
end BanicFourier

/-! ## PoissonScoreCells -/

namespace OMA.OccupancyScores

/-- The joint mass at a specified count vector of total s from r independent
Poisson coordinates has this form, with c the product of reciprocal factorials. -/
noncomputable def mass (c r : ℝ) (s : ℕ) (t : ℝ) : ℝ :=
  c * Real.exp (-r*t) * t^s

noncomputable def score₁ (r : ℝ) (s : ℕ) (t : ℝ) : ℝ := (s:ℝ)/t - r

noncomputable def score₂ (r : ℝ) (s : ℕ) (t : ℝ) : ℝ :=
  (((s:ℝ)-r*t)^2-s) / t^2

theorem mass_deriv (c r : ℝ) (s : ℕ) (t : ℝ) (ht : t ≠ 0) :
    HasDerivAt (mass c r s) (mass c r s t * score₁ r s t) t := by
  have h := (((hasDerivAt_id' t).const_mul (-r)).exp.const_mul c).mul
    ((hasDerivAt_id' t).pow s)
  convert! h using 1
  simp only [mass, score₁, Pi.pow_apply, Pi.mul_apply, mul_one]
  cases s with
  | zero => simp <;> ring
  | succ k =>
    simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]
    field_simp
    ring

theorem score₁_deriv (r : ℝ) (s : ℕ) (t : ℝ) (ht : t ≠ 0) :
    HasDerivAt (score₁ r s) (-(s:ℝ)/t^2) t := by
  convert! ((hasDerivAt_const t (s:ℝ)).div (hasDerivAt_id' t) ht).sub_const r using 1
  ring

theorem mass_deriv₂ (c r : ℝ) (s : ℕ) (t : ℝ) (ht : t ≠ 0) :
    HasDerivAt (fun u => mass c r s u * score₁ r s u)
      (mass c r s t * score₂ r s t) t := by
  convert! (mass_deriv c r s t ht).mul (score₁_deriv r s t ht) using 1
  try dsimp [score₁,score₂]
  field_simp
  ring


/-- A cell containing no integer strictly between its endpoints needs only
its two Poisson mass values to bound the mass at every interior rate. -/
theorem mass_cell_upper (c : ℝ) (hc : 0 ≤ c) (k : ℕ) {l r t : ℝ}
    (hl : 0 < l) (ht : t ∈ Set.Icc l r) (hk : (k:ℝ) ≤ l ∨ r ≤ (k:ℝ)) :
    mass c 1 k t ≤ max (mass c 1 k l) (mass c 1 k r) := by
  have hpos (x : ℝ) (hx : x ∈ Set.Icc l r) : 0 < x := hl.trans_le hx.1
  have hmass (x : ℝ) (hx : x ∈ Set.Icc l r) : 0 ≤ mass c 1 k x := by
    dsimp [mass]
    exact mul_nonneg (mul_nonneg hc (Real.exp_pos _).le) (pow_nonneg (hpos x hx).le _)
  have hcont : ContinuousOn (mass c 1 k) (Set.Icc l r) :=
    fun x hx => (mass_deriv c 1 k x (hpos x hx).ne').continuousAt.continuousWithinAt
  have hd (x : ℝ) (hx : x ∈ interior (Set.Icc l r)) :=
    (mass_deriv c 1 k x (hpos x (interior_subset hx)).ne').hasDerivWithinAt (s := interior (Set.Icc l r))
  have hlr := ht.1.trans ht.2
  rcases hk with hk | hk
  · have mono := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc l r) hcont hd (fun x hx => by
      have hxr : x ∈ Set.Icc l r := interior_subset hx
      apply mul_nonpos_of_nonneg_of_nonpos (hmass x hxr)
      apply sub_nonpos.mpr
      exact (div_le_one (hpos x hxr)).mpr (hk.trans hxr.1))
    exact (mono (Set.left_mem_Icc.mpr hlr) ht ht.1).trans (le_max_left _ _)
  · have mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc l r) hcont hd (fun x hx => by
      have hxr : x ∈ Set.Icc l r := interior_subset hx
      apply mul_nonneg (hmass x hxr)
      apply sub_nonneg.mpr
      exact (one_le_div (hpos x hxr)).mpr (hxr.2.trans hk))
    exact (mono ht (Set.right_mem_Icc.mpr hlr) ht.2).trans (le_max_right _ _)

#print axioms mass_cell_upper

end OMA.OccupancyScores

/-! ## PoissonScoreMoments -/

namespace OMA.OccupancyScores

open ProbabilityTheory
open scoped NNReal

/-- Factorial moments of any order of the actual Poisson mass. -/
theorem poisson_factorial_moments (u : ℝ≥0) (k : ℕ) :
    HasSum (fun n : ℕ => (poissonMeasure u).real {n} * n.descFactorial k) ((u:ℝ)^k) := by
  let f (n : ℕ) := (poissonMeasure u).real {n} * (n.descFactorial k : ℝ)
  change HasSum f _
  have sum_head : ∑ j ∈ Finset.range k, f j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [f, Nat.descFactorial_of_lt (Finset.mem_range.mp hj)]
  have shift (n : ℕ) : f (n+k) = (u:ℝ)^k * (Real.exp (-u) * (u:ℝ)^n / n.factorial) := by
    have key : n.factorial * (n+k).descFactorial k = (n+k).factorial := by
      simpa using (Nat.factorial_mul_descFactorial (show k ≤ n+k by omega))
    have key' : (n.factorial:ℝ) * ((n+k).descFactorial k:ℝ) = ((n+k).factorial:ℝ) := by exact_mod_cast key
    dsimp only [f]
    rw [poissonMeasure_real_singleton, pow_add]
    have hn : (n.factorial:ℝ) ≠ 0 := by positivity
    have hk : ((n+k).factorial:ℝ) ≠ 0 := by positivity
    field_simp
    rw [← key']
    ring
  rw [← hasSum_nat_add_iff' k, sum_head, sub_zero]
  simpa only [shift, mul_one] using (hasSum_one_poissonMeasure u).mul_left ((u:ℝ)^k)


private theorem first_poly (u : ℝ) (n : ℕ) :
    ((n:ℝ)-u)^2 =
      (n.descFactorial 2:ℝ) + (1-2*u)*(n.descFactorial 1:ℝ)
        + u^2*(n.descFactorial 0:ℝ) := by
  cases n with
  | zero => simp [Nat.descFactorial]
  | succ n => simp [Nat.descFactorial]; ring

private theorem second_poly (u : ℝ) (n : ℕ) :
    (((n:ℝ)-u)^2-n)^2 =
      (n.descFactorial 4:ℝ) + (4-4*u)*(n.descFactorial 3:ℝ)
      + (6*u^2-8*u+2)*(n.descFactorial 2:ℝ)
      + (-4*u^3+4*u^2)*(n.descFactorial 1:ℝ) + u^4*(n.descFactorial 0:ℝ) := by
  rcases n with _ | _ | _ | _ | n
  all_goals simp [Nat.descFactorial] <;> ring

theorem poisson_centered_second_moment (u : ℝ≥0) :
    HasSum (fun n : ℕ => (poissonMeasure u).real {n} * ((n:ℝ)-(u:ℝ))^2) (u:ℝ) := by
  have h := ((poisson_factorial_moments u 2).add
    ((poisson_factorial_moments u 1).mul_left (1-2*(u:ℝ)))).add
    ((poisson_factorial_moments u 0).mul_left ((u:ℝ)^2))
  convert! h using 1
  · funext n
    rw [first_poly]
    ring
  · ring

theorem poisson_second_score_numerator_moment (u : ℝ≥0) :
    HasSum (fun n : ℕ => (poissonMeasure u).real {n} *
      (((n:ℝ)-(u:ℝ))^2-(n:ℝ))^2) (2*(u:ℝ)^2) := by
  have h := ((((poisson_factorial_moments u 4).add
    ((poisson_factorial_moments u 3).mul_left (4-4*(u:ℝ)))).add
    ((poisson_factorial_moments u 2).mul_left (6*(u:ℝ)^2-8*(u:ℝ)+2))).add
    ((poisson_factorial_moments u 1).mul_left (-4*(u:ℝ)^3+4*(u:ℝ)^2))).add
    ((poisson_factorial_moments u 0).mul_left ((u:ℝ)^4))
  convert! h using 1
  · funext n
    rw [second_poly]
    ring
  · ring

#print axioms poisson_second_score_numerator_moment

end OMA.OccupancyScores

/-! ## PoissonAbsoluteLipschitz -/

namespace OMA.OccupancyAbsoluteMoment

open ProbabilityTheory
open scoped NNReal

noncomputable def mass (t : ℝ≥0) (n : ℕ) : ℝ := (poissonMeasure t).real {n}

noncomputable def cumulative (t : ℝ≥0) (k : ℕ) : ℝ := ∑ n ∈ Finset.range (k+1), mass t n

theorem mass_one (t : ℝ≥0) : HasSum (mass t) 1 := by
  change HasSum (fun n : ℕ => (poissonMeasure t).real {n}) 1
  simpa only [poissonMeasure_real_singleton] using hasSum_one_poissonMeasure t

theorem recurrence (t : ℝ≥0) (n : ℕ) : (↑(n+1):ℝ) * mass t (n+1) = t * mass t n := by
  simp only [mass,poissonMeasure_real_singleton, pow_succ, Nat.factorial_succ, Nat.cast_mul]
  have hn : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
  have hnf : (n.factorial:ℝ) ≠ 0 := by positivity
  field_simp

theorem first_moment (t : ℝ≥0) : HasSum (fun n : ℕ => (n:ℝ)*mass t n) (t:ℝ) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero, recurrence]
  simpa only [mul_one] using (mass_one t).mul_left (t:ℝ)

theorem truncated_first (t : ℝ≥0) (k : ℕ) :
    ∑ n ∈ Finset.range (k+1), (n:ℝ)*mass t n = t * ∑ n ∈ Finset.range k, mass t n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (f := mass t), recurrence, mul_add, ih]

/-- Closed form for E|k-X| under Mathlib's Poisson law, including t=0. -/
theorem abs_first (t : ℝ≥0) (k : ℕ) :
    HasSum (fun n : ℕ => mass t n * |(k:ℝ)-(n:ℝ)|)
      (((k:ℝ)-t)*(2*cumulative t k-1)+2*t*mass t k) := by
  let corr (n : ℕ) : ℝ := if n ∈ Finset.range (k+1) then 2*((k:ℝ)-(n:ℝ))*mass t n else 0
  have hc : HasSum corr (∑ n ∈ Finset.range (k+1), corr n) :=
    hasSum_sum_of_ne_finset_zero fun n hn => by simp only [corr, if_neg hn]
  have hsum : ∑ n ∈ Finset.range (k+1), corr n =
      2*((k:ℝ)*cumulative t k - t*(cumulative t k-mass t k)) := by
    calc
      _ = ∑ n ∈ Finset.range (k+1), 2*((k:ℝ)*mass t n-(n:ℝ)*mass t n) := by
        apply Finset.sum_congr rfl
        intro n hn
        simp only [corr, if_pos hn]; ring
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, truncated_first]
        simp [cumulative, Finset.sum_range_succ]
  have combined := ((first_moment t).sub ((mass_one t).mul_left (k:ℝ))).add hc
  convert! combined using 1
  · funext n
    by_cases hn : n ≤ k
    · have hx : (n:ℝ) ≤ (k:ℝ) := by exact_mod_cast hn
      simp only [corr, Finset.mem_range, Nat.lt_succ_iff, if_pos hn, abs_of_nonneg (sub_nonneg.mpr hx)]
      ring
    · have hx : (k:ℝ) ≤ (n:ℝ) := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hn))
      simp only [corr, Finset.mem_range, Nat.lt_succ_iff, if_neg hn, abs_of_nonpos (sub_nonpos.mpr hx)]
      ring
  · rw [hsum]
    ring

theorem abs_integral (t : ℝ≥0) (k : ℕ) :
    ∫ n : ℕ, |(k:ℝ)-(n:ℝ)| ∂(poissonMeasure t) =
      (((k:ℝ)-t)*(2*cumulative t k-1)+2*t*mass t k) := by
  rw [integral_poissonMeasure]
  simpa only [mass, poissonMeasure_real_singleton, smul_eq_mul]
    using (abs_first t k).tsum_eq


open MeasureTheory

theorem cast_integrable (t : ℝ≥0) :
    Integrable (fun n : ℕ => (n:ℝ)) (poissonMeasure t) := by
  apply integrable_poissonMeasure_iff.mpr
  convert! (first_moment t).summable using 1
  funext n
  simp [mass, poissonMeasure_real_singleton, mul_comm]

theorem cast_integral (t : ℝ≥0) :
    ∫ n : ℕ, (n:ℝ) ∂(poissonMeasure t) = t := by
  rw [integral_poissonMeasure]
  simpa [mass, poissonMeasure_real_singleton, mul_comm] using (first_moment t).tsum_eq

/-- The absolute first moment centered at k changes by at most the mean of
the independent increment when the Poisson rate increases. -/
theorem abs_mean_incr (s u : ℝ≥0) (k : ℕ) :
    |(∫ n : ℕ, |(k:ℝ)-n| ∂(poissonMeasure (s+u))) -
      ∫ n : ℕ, |(k:ℝ)-n| ∂(poissonMeasure s)| ≤ (u:ℝ) := by
  let μ := (poissonMeasure s).prod (poissonMeasure u)
  let A := fun p : ℕ × ℕ => |(k:ℝ)-((p.1:ℝ)+(p.2:ℝ))|
  let B := fun p : ℕ × ℕ => |(k:ℝ)-(p.1:ℝ)|
  let D := fun p : ℕ × ℕ => (p.2:ℝ)
  have hfst : Integrable (fun p : ℕ × ℕ => (p.1:ℝ)) μ := (cast_integrable s).comp_fst _
  have hD : Integrable D μ := (cast_integrable u).comp_snd _
  have hA : Integrable A μ := ((integrable_const (k:ℝ)).sub (hfst.add hD)).abs
  have hB : Integrable B μ := ((integrable_const (k:ℝ)).sub hfst).abs
  have hB0 : (∫ p, B p ∂μ) = ∫ n : ℕ, |(k:ℝ)-n| ∂(poissonMeasure s) := by
    change (∫ p, B p ∂((poissonMeasure s).prod (poissonMeasure u))) = _
    rw [integral_prod _ hB]
    simp [B]
  have hA0 : (∫ p, A p ∂μ) = ∫ n : ℕ, |(k:ℝ)-n| ∂(poissonMeasure (s+u)) := by
    rw [← poissonMeasure_conv_poissonMeasure, Measure.conv, integral_map]
    · simp [A,Nat.cast_add,μ]
    · fun_prop
    · exact Measurable.aestronglyMeasurable .of_discrete
  have hD0 : (∫ p, D p ∂μ) = u := by
    change (∫ p, D p ∂((poissonMeasure s).prod (poissonMeasure u))) = _
    rw [integral_prod _ hD]
    simp [D,cast_integral]
  rw [← hA0, ← hB0, ← hD0, ← integral_sub hA hB]
  calc
    _ ≤ ∫ p, |A p-B p| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) (fun p => A p-B p)
    _ ≤ _ := by
      apply integral_mono (hA.sub hB).abs hD
      intro p
      have h := abs_abs_sub_abs_le_abs_sub ((k:ℝ)-((p.1:ℝ)+(p.2:ℝ))) ((k:ℝ)-(p.1:ℝ))
      simpa [A,B,D, sub_add_eq_sub_sub, sub_sub_sub_cancel_left] using h

#print axioms abs_mean_incr
end OMA.OccupancyAbsoluteMoment

/-! ## OccupancyExponential -/

namespace OMA.OccupancyExponential

open Filter
open scoped Topology

noncomputable def partialSum (x : ℝ) (n : ℕ) :=
  ∑ j ∈ Finset.range n, (-1:ℝ)^j * (x^j / j.factorial)

theorem bracket {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    partialSum x (2*k) ≤ Real.exp (-x) ∧ Real.exp (-x) ≤ partialSum x (2*k+1) := by
  let terms (j : ℕ) : ℝ := x^j / j.factorial
  have anti : Antitone terms := by
    apply antitone_nat_of_succ_le
    intro j
    dsimp [terms]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    have hj : 0 < (j.factorial:ℝ) := by positivity
    have hj' : 0 < (j:ℝ)+1 := by positivity
    rw [div_le_div_iff₀ (mul_pos hj' hj) hj]
    have hle : x ≤ (j:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    nlinarith [mul_nonneg (mul_nonneg (pow_nonneg hx j) hj.le) (sub_nonneg.mpr hle)]
  have H : HasSum (fun j : ℕ => (-1:ℝ)^j * terms j) (Real.exp (-x)) := by
    rw [Real.exp_eq_exp_ℝ]
    convert! NormedSpace.expSeries_div_hasSum_exp (-x) using 1
    funext j
    simp only [terms, neg_eq_neg_one_mul x, mul_pow, mul_div_assoc]
  exact ⟨Antitone.alternating_series_le_tendsto H.tendsto_sum_nat anti k,
    Antitone.tendsto_le_alternating_series H.tendsto_sum_nat anti k⟩

/-- The 95/96 truncation and twelve exact squarings used by the verifier. -/
theorem scaled_bracket {t lo hi : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 400)
    (hl0 : 0 ≤ lo) (hl : lo ≤ partialSum (t/4096) 96)
    (hu : partialSum (t/4096) 97 ≤ hi) :
    lo^4096 ≤ Real.exp (-t) ∧ Real.exp (-t) ≤ hi^4096 := by
  have h := bracket (x := t/4096) (by positivity) (by linarith) 48
  change partialSum _ 96 ≤ _ ∧ _ ≤ partialSum _ 97 at h
  have he : Real.exp (-t) = Real.exp (-(t/4096))^4096 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [he]
  exact ⟨pow_le_pow_left₀ hl0 (hl.trans h.1) _, pow_le_pow_left₀ (Real.exp_pos _).le (h.2.trans hu) _⟩

#print axioms scaled_bracket

end OMA.OccupancyExponential

/-! ## OccupancyInterpolation -/

namespace OMA.OccupancyInterpolation

open Set

/-- If the second derivative is bounded below by -M on a cell, endpoint
bounds plus M times the squared cell width divided by eight bound its maximum. -/
theorem cell_upper {f f₁ f₂ : ℝ → ℝ} {a b x M : ℝ}
    (hx : x ∈ Icc a b) (hM : 0 ≤ M) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f₁ t) t)
    (hdd : ∀ t ∈ Ioo a b, HasDerivAt f₁ (f₂ t) t)
    (hcurv : ∀ t ∈ Ioo a b, -M ≤ f₂ t) :
    f x ≤ max (f a) (f b) + M * (b-a)^2 / 8 := by
  let p (t : ℝ) := M / 2 * (t-a) * (t-b)
  let p₁ (t : ℝ) := M / 2 * ((t-b)+(t-a))
  have hp (t : ℝ) : HasDerivAt p (p₁ t) t := by
    convert! (((hasDerivAt_id t).sub_const a).const_mul (M/2)).mul
      ((hasDerivAt_id t).sub_const b) using 1 <;> (try simp [p₁, id]) <;> ring
  have hp₁ (t : ℝ) : HasDerivAt p₁ M t := by
    convert! (((hasDerivAt_id t).sub_const b).add
      ((hasDerivAt_id t).sub_const a)).const_mul (M/2) using 1 <;> (try simp [p₁, id]) <;> ring
  have cv : ConvexOn ℝ (Icc a b) (fun t => f t + p t) := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (f' := fun t => f₁ t + p₁ t)
      (f'' := fun t => f₂ t + M) (convex_Icc a b)
    · exact hc.add (fun t _ => (hp t).continuousAt.continuousWithinAt)
    · intro t ht
      exact ((hd t (by simpa using ht)).add (hp t)).hasDerivWithinAt
    · intro t ht
      exact ((hdd t (by simpa using ht)).add (hp₁ t)).hasDerivWithinAt
    · intro t ht
      have := hcurv t (by simpa using ht)
      linarith
  have hab := hx.1.trans hx.2
  have h := cv.le_max_of_mem_Icc (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hx
  simp only [p, sub_self, mul_zero, zero_mul, add_zero] at h
  nlinarith [mul_nonneg hM (sq_nonneg (2*x-a-b))]

#print axioms cell_upper

end OMA.OccupancyInterpolation

/-! ## OccupancyCurvature -/

namespace OMA.OccupancyCurvature

/-- The Gaussian benchmark strictly dominates the verified interval ceiling. -/
theorem threshold_lt_limit :
    (1052259116 : ℝ)/1000000000 < 8/3+(4*Real.sqrt 3-12)/Real.pi := by
  have hs : (17320508 : ℝ)/10000000 < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),Real.sqrt_nonneg 3]
  have hp := Real.pi_gt_d6
  have hp0 := Real.pi_pos
  rw [← sub_lt_iff_lt_add', lt_div_iff₀ hp0]
  linarith

/-- Elementary scalar step in bounding the second derivative of q(t)/t. -/
theorem quotient_second_bound {q q₁ q₂ t : ℝ} (ht : 16 ≤ t)
    (hq : |q| ≤ 2*t) (hq₁ : |q₁| ≤ 8*Real.sqrt t) (hq₂ : |q₂| ≤ 16*Real.sqrt 2) :
    |q₂/t - 2*q₁/t^2 + 2*q/t^3| ≤ (16*Real.sqrt 2 + 4 + 1/4)/t := by
  have tpos : 0 < t := by linarith
  have hs : 4 ≤ Real.sqrt t := by nlinarith [Real.sq_sqrt tpos.le,Real.sqrt_nonneg t]
  have hqt : 16*Real.sqrt t ≤ 4*t := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg t) (sub_nonneg.mpr hs),Real.sq_sqrt tpos.le]
  have hc₁ : |2*q₁/t^2| ≤ 4/t := by
    rw [abs_div,abs_of_pos (sq_pos_of_pos tpos),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    rw [div_le_div_iff₀ (sq_pos_of_pos tpos) tpos]
    nlinarith [mul_le_mul_of_nonneg_right hqt tpos.le, mul_le_mul_of_nonneg_right hq₁ tpos.le]
  have hc₀ : |2*q/t^3| ≤ (1/4)/t := by
    rw [abs_div,abs_of_pos (pow_pos tpos 3),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    rw [div_le_div_iff₀ (pow_pos tpos 3) tpos]
    nlinarith [mul_le_mul_of_nonneg_right hq tpos.le,
      mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg t)]
  have hc₂ : |q₂/t| ≤ (16*Real.sqrt 2)/t := by
    simpa [abs_div, abs_of_pos tpos] using (div_le_div_of_nonneg_right hq₂ tpos.le)
  calc
    _ ≤ |q₂/t - 2*q₁/t^2| + |2*q/t^3| := abs_add_le _ _
    _ ≤ (|q₂/t|+|2*q₁/t^2|)+|2*q/t^3| := by gcongr; exact abs_sub _ _
    _ ≤ (16*Real.sqrt 2)/t+4/t+(1/4)/t := by linarith
    _ = _ := by ring

/-- Combining three- and four-coordinate scores with the indicator score.
H₃ and H₄ represent the second derivatives of normalized moments q₃/t,q₄/t. -/
theorem profile_curvature {H₃ H₄ A t : ℝ} (ht : 16 ≤ t)
    (h₃ : |H₃| ≤ (16*Real.sqrt 2+4+1/4)/t)
    (h₄ : |H₄| ≤ (16*Real.sqrt 2+4+1/4)/t)
    (hA : |A| ≤ 4*Real.sqrt 2/t) : |2*H₃-3*H₄-4*A| ≤ 158/t := by
  have hg : Real.sqrt 2 < 1415/1000 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg 2]
  have hr := (abs_le.mp h₃); have hs := (abs_le.mp h₄); have ha := (abs_le.mp hA)
  have tpos : 0 < t := by linarith
  apply abs_le.mpr
  constructor <;> field_simp [tpos.ne'] at * <;> nlinarith

#print axioms threshold_lt_limit
#print axioms quotient_second_bound
#print axioms profile_curvature

end OMA.OccupancyCurvature

/-! ## OccupancyGeometricTail -/

namespace OMA.OccupancyTail

theorem geometric_tail (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (h : ∀ n, 2*a (n+1) ≤ a n) : ∑' n, a n ≤ 2*a 0 := by
  have hle (n : ℕ) : a n ≤ a 0 * (1/2:ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc]
      linarith [h n]
  have hg := (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left (a 0)
  have hs := hg.summable.of_nonneg_of_le ha hle
  have hsum := hs.tsum_le_tsum hle hg.summable
  rw [hg.tsum_eq] at hsum
  norm_num at hsum
  linarith only [hsum]

theorem half_ratio {rate c K k p q : ℝ} (hrate : 0 ≤ rate) (hc : 0 ≤ c)
    (hK : 0 < K) (hk : K ≤ k) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hcut : 2*rate*(K+1) ≤ K^2) (hrec : (k+1)*q = rate*p) :
    2*q*(k+1+c)^2 ≤ p*(k+c)^2 := by
  have hk0 := hK.trans_le hk
  have hcmp : 2*rate*(k+1) ≤ k^2 := by
    apply le_of_mul_le_mul_right (a := K+1) _ (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hcut (show 0 ≤ k+1 by linarith),
      mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ k*K+k+K by positivity)]
  have hsq : ((k+1+c)*k)^2 ≤ ((k+c)*(k+1))^2 := by
    apply pow_le_pow_left₀ (by positivity)
    nlinarith
  apply le_of_mul_le_mul_right (a := (k+1)*k^2) _ (by positivity)
  calc
    _ = (2*rate*p)*((k+1+c)*k)^2 := by linear_combination (2*(k+1+c)^2*k^2) * hrec
    _ ≤ (2*rate*p)*((k+c)*(k+1))^2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (2*rate*(k+1))*(p*(k+c)^2*(k+1)) := by ring
    _ ≤ k^2*(p*(k+c)^2*(k+1)) := mul_le_mul_of_nonneg_right hcmp (by positivity)
    _ = _ := by ring

/-- Summed quadratic envelope used for the omitted Poisson tails. k begins
at the first omitted count (thus K here is K+1 in the Python certificate). -/
theorem poisson_weighted_tail (p : ℕ → ℝ) (rate c : ℝ) (K : ℕ)
    (hK : 0 < K) (hrate : 0 ≤ rate) (hc : 0 ≤ c) (hp : ∀ n, 0 ≤ p n)
    (hcut : 2*rate*((K:ℝ)+1) ≤ (K:ℝ)^2)
    (hrec : ∀ n : ℕ, ((n:ℝ)+1)*p (n+1) = rate*p n) :
    ∑' j : ℕ, p (K+j)*(((K+j:ℕ):ℝ)+c)^2 ≤ 2*p K*((K:ℝ)+c)^2 := by
  have H := geometric_tail (fun j : ℕ => p (K+j)*(((K+j:ℕ):ℝ)+c)^2)
    (fun j => mul_nonneg (hp _) (sq_nonneg _)) (fun j => by
      have H := half_ratio (k := ((K+j:ℕ):ℝ)) hrate hc (by exact_mod_cast hK)
        (by exact_mod_cast Nat.le_add_right K j) (hp _) (hp _) hcut (hrec (K+j))
      simpa only [Nat.cast_add, Nat.cast_one, mul_assoc, add_assoc] using H)
  simpa [mul_assoc] using H

#print axioms poisson_weighted_tail

end OMA.OccupancyTail

/-! ## IntervalRounding -/

namespace MultinomialLocalization.IntervalArithmetic

/-- One outward-rounded step, on signed endpoints. -/
def roundUp (x d : ℤ) : ℤ := -((-x)/d)
structure Bounds where
  lo : ℤ
  hi : ℤ
deriving Repr
def encloses (b : Bounds) (unit : ℤ) (x : ℝ) : Prop :=
  (b.lo : ℝ) ≤ unit*x ∧ unit*x ≤ b.hi
def scaleRound (b : Bounds) (z d : ℤ) : Bounds :=
  ⟨b.lo*z/d, roundUp (b.hi*z) d⟩
def squareRound (b : Bounds) (unit : ℤ) : Bounds :=
  ⟨b.lo^2/unit,roundUp (b.hi^2) unit⟩

theorem floor_product (x : ℤ) {d : ℤ} (hd : 0 < d) :
    ((x/d : ℤ) : ℝ) * (d : ℝ) ≤ (x : ℝ) := by
  exact_mod_cast Int.ediv_mul_le x hd.ne'

theorem ceil_product (x : ℤ) {d : ℤ} (hd : 0 < d) :
    (x : ℝ) ≤ (roundUp x d : ℝ) * (d : ℝ) := by
  unfold roundUp
  push_cast
  have hh := floor_product (-x) hd
  push_cast at hh
  linarith

theorem scaleRound_sound (b : Bounds) {u z d : ℤ} {x : ℝ} (h : encloses b u x)
    (hz : 0 ≤ z) (hd : 0 < d) :
    encloses (scaleRound b z d) u (x*z/d) := by
  obtain ⟨l,r⟩ := h
  have z0 : (0:ℝ) ≤ z := by exact_mod_cast hz
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  rw [encloses, scaleRound]
  dsimp only
  rw [←mul_div_assoc]
  constructor
  · apply (le_div_iff₀ d0).2
    have q := floor_product (b.lo*z) hd
    push_cast at q
    nlinarith only [q,mul_le_mul_of_nonneg_right l z0]
  · apply (div_le_iff₀ d0).2
    have q := ceil_product (b.hi*z) hd
    push_cast at q
    nlinarith only [q,mul_le_mul_of_nonneg_right r z0]

theorem squareRound_sound (b : Bounds) {u : ℤ} {x : ℝ}
    (hu : 0 < u) (hl : 0 ≤ b.lo) (h : encloses b u x) :
    encloses (squareRound b u) u (x^2) := by
  obtain ⟨l,r⟩ := h
  have u0 : (0:ℝ) < u := by exact_mod_cast hu
  have lo0 : (0:ℝ) ≤ b.lo := by exact_mod_cast hl
  have left := pow_le_pow_left₀ lo0 l 2
  have right := pow_le_pow_left₀ (lo0.trans l) r 2
  have a := floor_product (b.lo^2) hu
  have c := ceil_product (b.hi^2) hu
  push_cast at a c
  refine ⟨?_,?_⟩
  · apply le_of_mul_le_mul_right (a := (u : ℝ)) _ u0
    change (((b.lo^2/u : ℤ) : ℝ) * u) ≤ _
    nlinarith only [a,left]
  · apply le_of_mul_le_mul_right (a := (u : ℝ)) _ u0
    change _ ≤ (roundUp (b.hi^2) u : ℝ)*u
    nlinarith only [c,right]

/-- Fixed-point recurrence for the successive Poisson masses. -/
def iterateMass (b : Bounds) (z q : ℕ) : ℕ → Bounds
  | 0 => b
  | k+1 => scaleRound (iterateMass b z q k) z ((k+1)*q)

theorem iterateMass_sound (b : Bounds) (u : ℤ) (z q : ℕ) (hq : 0 < q)
    (mass : ℕ → ℝ) (h0 : encloses b u (mass 0))
    (hstep : ∀ k : ℕ, mass (k+1) = mass k * z / (((k:ℝ)+1)*q)) :
    ∀ k : ℕ, encloses (iterateMass b z q k) u (mass k) := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    rw [hstep,iterateMass]
    have hh := scaleRound_sound (iterateMass b z q k) ih (z := (z:ℤ))
      (d := (((k:ℤ)+1)*q)) (by positivity) (by positivity)
    exact_mod_cast hh

#print axioms scaleRound_sound
#print axioms squareRound_sound
#print axioms iterateMass_sound
end MultinomialLocalization.IntervalArithmetic

/-! ## CertifiedExponent -/

namespace MultinomialLocalization.IntervalArithmetic

def signed (k : ℕ) (v : Bounds) : Bounds :=
  if Even k then v else ⟨-v.hi,-v.lo⟩

theorem signed_sound {u : ℤ} {x : ℝ} {v : Bounds} (k : ℕ) (h : encloses v u x) :
    encloses (signed k v) u ((-1:ℝ)^k*x) := by
  rcases h with ⟨h₁,h₂⟩
  by_cases hk : Even k
  · simpa [encloses,signed,hk,hk.neg_one_pow] using And.intro h₁ h₂
  · have ho : Odd k := Nat.not_even_iff_odd.mp hk
    simpa [encloses,signed,hk,ho.neg_one_pow] using And.intro (neg_le_neg h₂) (neg_le_neg h₁)

def signedSum (terms : ℕ → Bounds) (n : ℕ) : Bounds :=
  ⟨∑ k ∈ Finset.range n, (signed k (terms k)).lo,
   ∑ k ∈ Finset.range n, (signed k (terms k)).hi⟩

theorem signedSum_sound {u : ℤ} {f : ℕ → ℝ} {terms : ℕ → Bounds} (n : ℕ)
    (h : ∀ k, encloses (terms k) u (f k)) :
    encloses (signedSum terms n) u (∑ k ∈ Finset.range n, (-1:ℝ)^k * f k) := by
  unfold encloses signedSum
  dsimp only
  push_cast
  rw [Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun k _ => (signed_sound k (h k)).1,
         Finset.sum_le_sum fun k _ => (signed_sound k (h k)).2⟩

def positiveSquares (u : ℤ) (b : Bounds) : ℕ → Bounds
  | 0 => b
  | k+1 => let prev := positiveSquares u b k
           squareRound ⟨max 0 prev.lo, prev.hi⟩ u

theorem positiveSquares_sound {u : ℤ} {b : Bounds} {x : ℝ} (hu : 0 < u)
    (hx : 0 ≤ x) (hb : encloses b u x) (k : ℕ) :
    encloses (positiveSquares u b k) u (x^(2^k)) := by
  induction k with
  | zero => simpa [positiveSquares] using hb
  | succ k ih =>
    change encloses (squareRound _ u) u _
    rw [pow_succ (2:ℕ) k, pow_mul]
    apply squareRound_sound _ hu (le_max_left _ _)
    refine ⟨?_,ih.2⟩
    simp only [Int.cast_max, Int.cast_zero, max_le_iff]
    exact ⟨mul_nonneg (by exact_mod_cast hu.le) (pow_nonneg hx _),ih.1⟩

def smallExp (u : ℤ) (z q : ℕ) : Bounds :=
  let terms := iterateMass ⟨u,u⟩ z (4096*q)
  ⟨(signedSum terms 96).lo,(signedSum terms 97).hi⟩

theorem smallExp_sound {u : ℤ} {z q : ℕ} (hu : 0 < u) (hq : 0 < q) (hz : z ≤ 400*q) :
    encloses (smallExp u z q) u (Real.exp (-(z:ℝ)/(4096*q))) := by
  let t : ℝ := (z:ℝ)/(4096*q)
  let f := fun k : ℕ => t^k/k.factorial
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hu' : 0 < (u:ℝ) := by exact_mod_cast hu
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by
    dsimp [t]
    apply (div_le_iff₀ (by positivity)).2
    have hzn : (z:ℝ) ≤ 400*q := by exact_mod_cast hz
    linarith
  have hs (n : ℕ) : f (n+1) = f n * z / (((n:ℝ)+1)*((4096*q:ℕ):ℝ)) := by
    simp only [f,t,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,pow_succ]
    have hfac : (n.factorial:ℝ) ≠ 0 := by positivity
    have hn : (n:ℝ)+1 ≠ 0 := by positivity
    field_simp
    <;> ring
  have init : encloses (⟨u,u⟩:Bounds) u (f 0) := by simp [encloses,f]
  have hm := iterateMass_sound (⟨u,u⟩:Bounds) u z (4096*q) (by positivity) f init hs
  have b₁ := (signedSum_sound 96 hm).1
  have b₂ := (signedSum_sound 97 hm).2
  have h := OMA.OccupancyExponential.bracket ht0 ht1 48
  change OMA.OccupancyExponential.partialSum t 96 ≤ Real.exp (-t) ∧
    Real.exp (-t) ≤ OMA.OccupancyExponential.partialSum t 97 at h
  change encloses _ u (Real.exp (-(z:ℝ)/(4096*q)))
  rw [neg_div]
  exact ⟨b₁.trans (mul_le_mul_of_nonneg_left h.1 hu'.le),
         (mul_le_mul_of_nonneg_left h.2 hu'.le).trans b₂⟩

def expBounds (u : ℤ) (z q : ℕ) : Bounds := positiveSquares u (smallExp u z q) 12

theorem expBounds_sound {u : ℤ} {z q : ℕ} (hu : 0 < u) (hq : 0 < q) (hz : z ≤ 400*q) :
    encloses (expBounds u z q) u (Real.exp (-(z:ℝ)/q)) := by
  have h := positiveSquares_sound hu (Real.exp_pos _).le (smallExp_sound hu hq hz) 12
  have he : (Real.exp (-(z:ℝ)/(4096*q)))^(2^12:ℕ) = Real.exp (-(z:ℝ)/q) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  simpa only [expBounds,he] using h

#print axioms expBounds_sound
end MultinomialLocalization.IntervalArithmetic

/-! ## WindowFull -/

namespace MultinomialLocalization
/-- If the variance at a benchmark loses at most K sqrt N and its loss elsewhere
is at least min (d N) (a N/n + b n), every maximizer has square-root order. -/
theorem window_of_variance_bounds
    (v : ℕ → ℕ → ℝ) (L a b d K : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hK : 0 < K)
    (N₁ : ℕ)
    (hbench : ∀ N : ℕ, N₁ ≤ N → ∃ m : ℕ, 2 ≤ m ∧
      L * N - K * Real.sqrt N ≤ v N m)
    (hbound : ∀ N : ℕ, N₁ ≤ N → ∀ n : ℕ, 2 ≤ n →
      v N n ≤ max ((L-d)*N) (L*N - a*N/n - b*n)) :
    ∃ lower upper : ℝ, 0 < lower ∧ lower ≤ upper ∧
      ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        let best := fun n : ℕ => 2 ≤ n ∧ ∀ m : ℕ, 2 ≤ m → v N m ≤ v N n
        (∃ n : ℕ, best n) ∧ ∀ n : ℕ, best n →
          lower * Real.sqrt (N : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ upper * Real.sqrt (N : ℝ) := by
  obtain ⟨J, hJ⟩ := exists_nat_gt ((K/d)^2)
  refine ⟨a/K, max (a/K) (K/b), div_pos ha hK, le_max_left _ _, max N₁ (J+1), by omega, ?_⟩
  intro N hN
  have hN₁ : N₁ ≤ N := by omega
  have hJN : J < N := by omega
  have hNN : ((K/d)^2 : ℝ) < N := hJ.trans (by exact_mod_cast hJN)
  have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < N))
  have hsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ N)
  have hratio : K/d < Real.sqrt N := Real.lt_sqrt_of_sq_lt hNN
  have hKd : K < Real.sqrt N * d := (div_lt_iff₀ hd).1 hratio
  have hgap : K * Real.sqrt N < d * N := by
    have t := mul_lt_mul_of_pos_right hKd hs
    nlinarith [t, congrArg (fun x : ℝ => d*x) hsq]
  obtain ⟨m,hm,hvm⟩ := hbench N hN₁
  have in_window (n : ℕ) (hn : 2 ≤ n) (hv : v N m ≤ v N n) :
      (a/K)*Real.sqrt N ≤ (n : ℝ) ∧ (n : ℝ) ≤ (K/b)*Real.sqrt N := by
    have h := (hvm.trans hv).trans (hbound N hN₁ n hn)
    rcases (le_max_iff.mp h) with h | h
    · exfalso; nlinarith
    · have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hp : 0 ≤ a*(N : ℝ)/n := by positivity
      have hb' : 0 ≤ b*(n : ℝ) := by positivity
      have h1 : a*(N : ℝ)/n ≤ K*Real.sqrt N := by linarith
      have h2 : b*(n : ℝ) ≤ K*Real.sqrt N := by linarith
      have h3 := (div_le_iff₀ hn').mp h1
      have h4 : a*Real.sqrt N ≤ K*n := by
        apply le_of_mul_le_mul_right (a := Real.sqrt N) _ hs
        nlinarith [h3, congrArg (fun x : ℝ => a*x) hsq]
      constructor
      · calc
          a / K * Real.sqrt N = (a * Real.sqrt N)/K := by ring
          _ ≤ n := (div_le_iff₀ hK).mpr (by linarith)
      · calc
          (n : ℝ) ≤ K * Real.sqrt N / b := (le_div_iff₀ hb).mpr (by linarith)
          _ = K / b * Real.sqrt N := by ring
  obtain ⟨B, hB⟩ := exists_nat_gt ((K/b)*Real.sqrt N)
  have finite_dom (n : ℕ) (hn : 2 ≤ n) (hv : v N m ≤ v N n) : n ∈ Finset.Icc 2 B := by
    exact Finset.mem_Icc.mpr ⟨hn, by exact_mod_cast ((in_window n hn hv).2.trans hB.le)⟩
  obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image (Finset.Icc 2 B) (v N) ⟨m,finite_dom m hm le_rfl⟩
  have hmz := hmax m (finite_dom m hm le_rfl)
  refine ⟨⟨z,(Finset.mem_Icc.mp hz).1,?_⟩,?_⟩
  · intro k hk
    by_cases hv : v N m ≤ v N k
    · exact hmax k (finite_dom k hk hv)
    · exact (le_of_not_ge hv).trans hmz
  · intro k hk
    have hh := in_window k hk.1 (hk.2 m hm)
    exact ⟨hh.1,hh.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le)⟩


/-- Comparison with the limiting profile produces both loss terms at once.
Here N=n*t, F is the profile, E the endpoint contribution, and V the variance. -/
theorem dense_loss_bounds {N n t F E S V a A D : ℝ}
    (hn : 0 ≤ n) (ht : 0 < t) (hsize : N = n*t)
    (hglo : a / t ≤ S-F) (hghi : S-F ≤ A/t)
    (helo : a*t ≤ E) (hehi : E ≤ A*t)
    (hc : |V-(N*F-E)| ≤ D) :
    a*(n+t)-D ≤ S*N-V ∧ S*N-V ≤ A*(n+t)+D := by
  have l := mul_le_mul_of_nonneg_left ((div_le_iff₀ ht).mp hglo) hn
  have u := mul_le_mul_of_nonneg_left ((le_div_iff₀ ht).mp hghi) hn
  obtain ⟨err₁,err₂⟩ := abs_le.mp hc
  subst N
  constructor <;> nlinarith only [l,u,helo,hehi,err₁,err₂]

/-- Rounding the square root up supplies a feasible competing bin count, with
both bin count and mean occupancy no larger than twice the square-root scale. -/
theorem rounded_benchmark {N : ℕ} (hN : 4 ≤ N) :
    ∃ m : ℕ, 2 ≤ m ∧ Real.sqrt (N : ℝ) ≤ (m : ℝ) ∧
      (m : ℝ) ≤ 2 * Real.sqrt N ∧ (N : ℝ)/m ≤ Real.sqrt N := by
  let m : ℕ := ⌈Real.sqrt (N : ℝ)⌉₊
  have hs : 2 ≤ Real.sqrt (N : ℝ) := (Real.le_sqrt (by norm_num) (by positivity)).2 (by exact_mod_cast hN)
  have lo : Real.sqrt (N : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  have hi : (m : ℝ) < Real.sqrt N + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm : (2 : ℝ) ≤ m := hs.trans lo
  have hm' : 0 < (m : ℝ) := by linarith
  refine ⟨m, by exact_mod_cast hm, lo, by linarith, (div_le_iff₀ hm').mpr ?_⟩
  have z := mul_le_mul_of_nonneg_left lo (Real.sqrt_nonneg (N : ℝ))
  nlinarith only [z, Real.sq_sqrt (by positivity : 0 ≤ (N : ℝ))]

end MultinomialLocalization

#print axioms MultinomialLocalization.window_of_variance_bounds

#print axioms MultinomialLocalization.dense_loss_bounds
#print axioms MultinomialLocalization.rounded_benchmark

namespace MultinomialLocalization

/-- Conditional assembly for the actual upstream target. The two estimates are
mathematical hypotheses here. The source manuscript establishes them by the
Fourier and fixed-density calculations. -/
theorem original_from_variance_envelope
    (L a b d K : ℝ) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hK : 0 < K)
    (N₁ : ℕ)
    (hbench : ∀ N : ℕ, N₁ ≤ N → ∃ m : ℕ, 2 ≤ m ∧
      L * N - K * Real.sqrt N ≤ BanicSparseFinal.upstreamVariance N m)
    (hbound : ∀ N : ℕ, N₁ ≤ N → ∀ n : ℕ, 2 ≤ n →
      BanicSparseFinal.upstreamVariance N n ≤ max ((L-d)*N) (L*N - a*N/n - b*n)) :
    type_of% @_root_.OMA.S_arxiv_2611_14735.main :=
  window_of_variance_bounds BanicSparseFinal.upstreamVariance L a b d K ha hb hd hK N₁ hbench hbound

#print axioms original_from_variance_envelope
end MultinomialLocalization
namespace MultinomialLocalization

/-- The rational compact-occupancy certificate fits strictly below the exact
limiting Gaussian constant. -/
theorem certificate_below_gaussian :
    (1052259116 / 1000000000 : ℝ) < 8/3 + (4*Real.sqrt 3-12)/Real.pi := by
  have hr : (17320508/10000000 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hp := Real.pi_gt_d6
  have hm : (1052259116/1000000000-8/3 : ℝ)*Real.pi < 4*Real.sqrt 3-12 := by linarith
  have h := (lt_div_iff₀ Real.pi_pos).mpr hm
  linarith

/-- It suffices to establish the analytic upper estimates for fewer than
64N bins and a single benchmark at the ceiling of sqrt N. The remaining
bins satisfy the unconditional sparse bound for the upstream statistic. -/
theorem original_from_nonsparse
    (a b d K : ℝ) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hK : 0 < K)
    (hdsmall : d ≤ 1/20) (N₁ : ℕ) (hN₁ : 4 ≤ N₁)
    (hbench : ∀ N : ℕ, N₁ ≤ N →
      (8/3 + (4*Real.sqrt 3-12)/Real.pi) * N - K * Real.sqrt N ≤
        BanicSparseFinal.upstreamVariance N ⌈Real.sqrt (N : ℝ)⌉₊)
    (hbound : ∀ N : ℕ, N₁ ≤ N → ∀ n : ℕ, 2 ≤ n → n < 64*N →
      BanicSparseFinal.upstreamVariance N n ≤
      max ((8/3 + (4*Real.sqrt 3-12)/Real.pi-d)*N)
          ((8/3 + (4*Real.sqrt 3-12)/Real.pi)*N-a*N/n-b*n)) :
    type_of% @_root_.OMA.S_arxiv_2611_14735.main := by
  apply original_from_variance_envelope (8/3 + (4*Real.sqrt 3-12)/Real.pi) a b d K ha hb hd hK N₁
  · intro N hN
    have h : 2 ≤ Real.sqrt (N : ℝ) := (Real.le_sqrt (by norm_num) (by positivity)).2 (by exact_mod_cast hN₁.trans hN)
    have hh := h.trans (Nat.le_ceil _)
    exact ⟨_, by exact_mod_cast hh, hbench N hN⟩
  · intro N hN n hn
    by_cases h : n < 64*N
    · exact hbound N hN n hn h
    · refine (BanicSparseFinal.variance_at_many_bins (by omega) (by omega)).trans (le_trans ?_ (le_max_left _ _))
      have hG := BanicSparseFinal.gaussian_limit_lower
      have hB : 1 ≤ 8/3 + (4*Real.sqrt 3-12)/Real.pi - d := by linarith
      simpa using mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg N : (0:ℝ) ≤ N)

#print axioms certificate_below_gaussian
#print axioms original_from_nonsparse
end MultinomialLocalization
