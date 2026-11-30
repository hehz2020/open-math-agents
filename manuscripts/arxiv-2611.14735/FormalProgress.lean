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
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Tactic.IntervalCases
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.Integration
import Mathlib.Data.Nat.Choose.Sum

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
private def centeredUnitCharacter (t : ℝ) : ℂ := Complex.exp ((t:ℂ)*Complex.I)-1
private theorem jump_re (t : ℝ) : (centeredUnitCharacter t).re = Real.cos t-1 := by
  simp [centeredUnitCharacter,Complex.exp_mul_I,Complex.cos_ofReal_re,Complex.sin_ofReal_re]
private theorem jump_norm (t : ℝ) : ‖centeredUnitCharacter t‖^2 = -2*(centeredUnitCharacter t).re := by
  rw [jump_re,Complex.sq_norm]
  simp [centeredUnitCharacter,Complex.normSq_apply,Complex.exp_mul_I,Complex.cos_ofReal_re,Complex.sin_ofReal_re]
  nlinarith [Real.sin_sq_add_cos_sq t]
private theorem jump_taylor (t : ℝ) : ‖centeredUnitCharacter t-(t:ℂ)*Complex.I‖ ≤ 3*t^2 := by
  have ht : ‖(t:ℂ)*Complex.I‖ = |t| := by simp
  by_cases h : |t| ≤ 1
  · have hh := Complex.norm_exp_sub_one_sub_id_le (x:=(t:ℂ)*Complex.I) (ht.trans_le h)
    change ‖centeredUnitCharacter t-(t:ℂ)*Complex.I‖ ≤ _ at hh
    rw [ht, sq_abs] at hh
    nlinarith [sq_nonneg t]
  · have hx : ‖centeredUnitCharacter t‖ ≤ 2 := by
      have := norm_sub_le (Complex.exp ((t:ℂ)*Complex.I)) 1
      norm_num [centeredUnitCharacter] at this ⊢
      exact this
    have hw := norm_sub_le (centeredUnitCharacter t) ((t:ℂ)*Complex.I)
    rw [ht] at hw
    nlinarith [mul_nonneg (show 0 ≤ |t|-1 by linarith) (show 0 ≤ |t|+2 by positivity),sq_abs t]

private def symbol {ι : Type*} [Fintype ι] (w θ : ι → ℝ) : ℂ := ∑ i, (w i : ℂ) * centeredUnitCharacter (θ i)

private theorem symbol_dissipation {ι : Type*} [Fintype ι] (w θ : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ‖symbol w θ‖^2 ≤ (∑ i, w i)*(-2*(symbol w θ).re) := by
  have h1 : ‖symbol w θ‖ ≤ ∑ i, w i*‖centeredUnitCharacter (θ i)‖ := by
    unfold symbol
    simpa [norm_mul,Real.norm_eq_abs,abs_of_nonneg,hw] using
      norm_sum_le (Finset.univ : Finset ι) (fun i => (w i : ℂ)*centeredUnitCharacter (θ i))
  have h2 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (r:=fun i => w i*‖centeredUnitCharacter (θ i)‖)
    (f:=w) (g:=fun i => w i*‖centeredUnitCharacter (θ i)‖^2) Finset.univ (fun i _ => hw i)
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
  have eq : symbol w θ = ∑ i,(w i : ℂ)*(centeredUnitCharacter (θ i)-(θ i:ℂ)*Complex.I) := by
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

/-! ## FourierDampingIntegral -/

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

/-! ## JointPoissonRisk -/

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

namespace OMA.JointPoisson

open MeasureTheory ProbabilityTheory
open scoped NNReal

abbrev Counts (r : ℕ) := Fin r → ℕ

noncomputable def law (r : ℕ) (u : ℝ≥0) : Measure (Counts r) :=
  Measure.pi (fun _ : Fin r => poissonMeasure u)

instance (r : ℕ) (t : ℝ≥0) : IsProbabilityMeasure (law r t) := by unfold law; infer_instance

def total {r : ℕ} (x : Counts r) : ℕ := ∑ i, x i

noncomputable def coefficient {r : ℕ} (x : Counts r) : ℝ :=
  ∏ i, ((x i).factorial : ℝ)⁻¹

noncomputable def prob {r : ℕ} (x : Counts r) (t : ℝ) : ℝ :=
  coefficient x * Real.exp (-(r:ℝ)*t) * t^(total x)

theorem coefficient_nonneg {r : ℕ} (x : Counts r) : 0 ≤ coefficient x :=
  Finset.prod_nonneg fun _ _ => by positivity

theorem law_atom (r : ℕ) (t : ℝ≥0) (x : Counts r) :
    (law r t).real {x} = prob x t := by
  classical
  rw [law, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  simp only [← measureReal_def, poissonMeasure_real_singleton, div_eq_mul_inv,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum, prob, coefficient, total]
  rw [← Real.exp_nat_mul]
  ring_nf

theorem summable_atoms (r : ℕ) (t : ℝ≥0) : Summable (fun x : Counts r => prob x t) := by
  simp_rw [← law_atom]
  change Summable fun x : Counts r => ((law r t) {x}).toReal
  apply ENNReal.summable_toReal
  rw [← measure_iUnion (fun _ _ hij => Set.disjoint_singleton.mpr hij)
    (fun x : Counts r => measurableSet_singleton x)]
  apply measure_ne_top

/-- The product of inverse factorials supplies every finite exponential
moment, before normalizing the mass. -/
theorem summable_powers (r : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    Summable (fun x : Counts r => coefficient x * b^(total x)) := by
  have h := (summable_atoms r ⟨b,hb⟩).mul_left (Real.exp ((r:ℝ)*b))
  convert! h using 1
  funext x
  change coefficient x * b^(total x) = Real.exp ((r:ℝ)*b) * (coefficient x * Real.exp (-(r:ℝ)*b) * b^(total x))
  rw [show -(r:ℝ)*b = -((r:ℝ)*b) by ring, Real.exp_neg]
  field_simp

theorem nat_plus_one_le_exp (n : ℕ) : (n:ℝ)+1 ≤ (2:ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ]
    have hn : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
    linarith

theorem summable_polynomial_powers (r d : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    Summable (fun x : Counts r => coefficient x * ((total x:ℝ)+1)^d * b^(total x)) := by
  apply Summable.of_nonneg_of_le
  · intro x
    exact mul_nonneg (mul_nonneg (coefficient_nonneg x) (by positivity)) (pow_nonneg hb _)
  · intro x
    have h := pow_le_pow_left₀ (show 0 ≤ ((total x:ℝ)+1) by positivity) (nat_plus_one_le_exp _) d
    calc
      _ ≤ coefficient x * ((2:ℝ)^total x)^d * b^total x :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (coefficient_nonneg x)) (pow_nonneg hb _)
      _ = coefficient x * (2^d*b)^total x := by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]; ring
  · exact summable_powers r (mul_nonneg (by positivity) hb)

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


variable {r : ℕ}

noncomputable def major (M b : ℝ) (d : ℕ) (x : Counts r) : ℝ :=
  M*(coefficient x * ((total x:ℝ)+1)^d * b^(total x))

private theorem major_summable (M : ℝ) (d : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    Summable (major (r := r) M b d) :=
  (summable_polynomial_powers r d hb).mul_left M

private theorem weighted_bound {f : Counts r → ℝ} {a b t A : ℝ} (d : ℕ)
    (ha : 0 < a) (ht : t ∈ Set.Ioo a b)
    (hf : ∀ x, |f x| ≤ A*((total x:ℝ)+1)^d) (x : Counts r) :
    |f x * prob x t| ≤ major A b d x := by
  obtain ⟨hta,htb⟩ := ht
  have ht0 := ha.trans hta
  have he : Real.exp (-(r:ℝ)*t) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) ht0.le]
  have hp : 0 ≤ prob x t :=
    mul_nonneg (mul_nonneg (coefficient_nonneg x) (Real.exp_pos _).le) (pow_nonneg ht0.le _)
  rw [abs_mul,abs_of_nonneg hp]
  have hb : prob x t ≤ coefficient x * b^(total x) := by
    unfold prob
    calc
      _ ≤ (coefficient x * 1) * b^(total x) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left he (coefficient_nonneg x))
          (pow_le_pow_left₀ ht0.le htb.le _) (pow_nonneg ht0.le _)
        simpa using coefficient_nonneg x
      _ = _ := by ring
  calc
    _ ≤ (A * ((total x:ℝ)+1)^d) * (coefficient x * b^(total x)) :=
      mul_le_mul (hf x) hb hp ((abs_nonneg _).trans (hf x))
    _ = _ := by dsimp [major]; ring

private theorem score_bound (r n : ℕ) {a b t : ℝ} (ha : 0 < a) (ht : t ∈ Set.Ioo a b) :
    |score₁ r n t| ≤ ((r:ℝ)+1/a)*((n:ℝ)+1) := by
  have ht0 := ha.trans ht.1
  have hn : 0 ≤ (n:ℝ) := by positivity
  have hr : 0 ≤ (r:ℝ) := by positivity
  calc
    _ ≤ |(n:ℝ)/t| + |(r:ℝ)| := abs_sub _ _
    _ ≤ (n:ℝ)/a + r := by
      rw [abs_of_nonneg (div_nonneg hn ht0.le),abs_of_nonneg hr]
      exact add_le_add (div_le_div_of_nonneg_left hn ha ht.1.le) le_rfl
    _ ≤ _ := by
      rw [div_eq_mul_inv,one_div]
      nlinarith [mul_nonneg hr hn,inv_nonneg.mpr ha.le]

private theorem score_two_bound (r n : ℕ) {a b t : ℝ} (ha : 0 < a) (ht : t ∈ Set.Ioo a b) :
    |score₂ r n t| ≤ (((r:ℝ)+1/a)^2+1/a^2)*((n:ℝ)+1)^2 := by
  have ht0 := ha.trans ht.1
  have hn : 0 ≤ (n:ℝ) := by positivity
  have hr : 0 ≤ (r:ℝ) := by positivity
  have heq : score₂ r n t = (score₁ r n t)^2-(n:ℝ)/t^2 := by
    dsimp [score₁,score₂]; field_simp [ht0.ne']
  have hsq : (score₁ r n t)^2 ≤ (((r:ℝ)+1/a)*((n:ℝ)+1))^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (score_bound r n ha ht) 2
  have hfra : (n:ℝ)/t^2 ≤ (n:ℝ)/a^2 :=
    div_le_div_of_nonneg_left hn (by positivity) (pow_le_pow_left₀ ha.le ht.1.le 2)
  rw [heq]
  calc
    _ ≤ |(score₁ r n t)^2|+|(n:ℝ)/t^2| := abs_sub _ _
    _ ≤ (((r:ℝ)+1/a)*((n:ℝ)+1))^2+(n:ℝ)/a^2 := by
      rw [abs_of_nonneg (sq_nonneg _),abs_of_nonneg (div_nonneg hn (sq_nonneg t))]
      linarith
    _ ≤ (((r:ℝ)+1/a)*((n:ℝ)+1))^2+((n:ℝ)+1)^2/a^2 := by
      gcongr
      nlinarith [sq_nonneg (n:ℝ)]
    _ = _ := by ring

private theorem weight_score_bound {f : Counts r → ℝ} {a b t A C : ℝ} (d k : ℕ)
    (ha : 0 < a) (ht : t ∈ Set.Ioo a b) (hC : 0 ≤ C)
    (hf : ∀ x, |f x| ≤ A*((total x:ℝ)+1)^d) (x : Counts r) {v : ℝ}
    (hv : |v| ≤ C*((total x:ℝ)+1)^k) :
    |f x * (prob x t * v)| ≤ major (A*C) b (d+k) x := by
  rw [← mul_assoc,abs_mul]
  calc
    _ ≤ major A b d x * (C*((total x:ℝ)+1)^k) :=
      mul_le_mul (weighted_bound d ha ht hf x) hv (abs_nonneg _) ((abs_nonneg _).trans (weighted_bound d ha ht hf x))
    _ = _ := by dsimp [major]; rw [pow_add]; ring

noncomputable def testMean (f : Counts r → ℝ) (t : ℝ) : ℝ := ∑' x, f x * prob x t

noncomputable def testFirst (f : Counts r → ℝ) (t : ℝ) : ℝ :=
  ∑' x, f x * (prob x t * score₁ r (total x) t)

noncomputable def testSecond (f : Counts r → ℝ) (t : ℝ) : ℝ :=
  ∑' x, f x * (prob x t * score₂ r (total x) t)

/-- Both differentiations of a polynomial-growth joint Poisson test function
are legitimate on the positive rate axis. The index type comprises all
r-dimensional count vectors. The first and second derivatives use the actual
joint Poisson score for their total count. -/
theorem deriv_testMean {f : Counts r → ℝ} (d : ℕ) (A t : ℝ) (ht : 0 < t)
    (hf : ∀ x, |f x| ≤ A*((total x:ℝ)+1)^d) :
    HasDerivAt (testMean f) (testFirst f t) t ∧
      HasDerivAt (testFirst f) (testSecond f t) t := by
  let a := t/2
  let b := t+1
  have ha : 0 < a := by dsimp [a]; linarith
  have htb : t ∈ Set.Ioo a b := by constructor <;> dsimp [a,b] <;> linarith
  have hb := (ha.trans htb.1).trans htb.2
  let C := (r:ℝ)+1/a
  let D := C^2+1/a^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have h₁ (x : Counts r) (y : ℝ) (hy : y ∈ Set.Ioo a b) :
      ‖f x * (prob x y * score₁ r (total x) y)‖ ≤ major (A*C) b (d+1) x := by
    apply weight_score_bound d 1 ha hy hC hf
    simpa only [pow_one] using score_bound r (total x) ha hy
  have h₂ (x : Counts r) (y : ℝ) (hy : y ∈ Set.Ioo a b) :
      ‖f x * (prob x y * score₂ r (total x) y)‖ ≤ major (A*D) b (d+2) x := by
    exact weight_score_bound d 2 ha hy hD hf x (score_two_bound r (total x) ha hy)
  constructor
  · apply hasDerivAt_tsum_of_isPreconnected (major_summable (A*C) (d+1) hb.le)
      isOpen_Ioo isPreconnected_Ioo _ h₁ htb _ htb
    · intro x y hy
      exact (mass_deriv (coefficient x) r (total x) y (ha.trans hy.1).ne').const_mul (f x)
    · exact (major_summable A d hb.le).of_norm_bounded (weighted_bound d ha htb hf)
  · apply hasDerivAt_tsum_of_isPreconnected (major_summable (A*D) (d+2) hb.le)
      isOpen_Ioo isPreconnected_Ioo _ h₂ htb _ htb
    · intro x y hy
      exact (mass_deriv₂ (coefficient x) r (total x) y (ha.trans hy.1).ne').const_mul (f x)
    · exact (major_summable (A*C) (d+1) hb.le).of_norm_bounded (fun x => h₁ x t htb)

/-- The count-vector sum is the actual expectation for the product of r
Poisson measures, even under Mathlib's convention on divergent integrals. -/
theorem integral_eq_testMean (u : ℝ≥0) (f : Counts r → ℝ) :
    (∫ x, f x ∂(law r u)) = testMean f u := by
  classical
  calc
    _ = ∫ x, f x ∂(Measure.sum (fun y : Counts r => (law r u) {y} • Measure.dirac y)) := by
      rw [Measure.sum_smul_dirac]
    _ = ∑' x : Counts r, ((law r u) {x}).toReal • f x :=
      integral_sum_dirac (fun x => measure_ne_top _ _)
    _ = testMean f u := by
      unfold testMean
      apply tsum_congr
      intro x
      rw [← measureReal_def, law_atom, smul_eq_mul, mul_comm]

private theorem poisson_zero_atom : poissonMeasure 0 = Measure.dirac 0 := by
  apply Measure.ext_of_singleton
  intro x
  cases x with
  | zero => simp [poissonMeasure_singleton]
  | succ x => simp [poissonMeasure_singleton]

theorem total_hasLaw (r : ℕ) (u : ℝ≥0) :
    HasLaw (total (r := r)) (poissonMeasure (r*u)) (law r u) := by
  classical
  let X : Fin r → Counts r → ℕ := fun i x => x i
  have indep : iIndepFun X (law r u) :=
    iIndepFun_pi (μ := fun _ : Fin r => poissonMeasure u) (X := fun _ => id) (fun _ => aemeasurable_id)
  have eval (i : Fin r) : HasLaw (X i) (poissonMeasure u) (law r u) :=
    ⟨(measurable_pi_apply i).aemeasurable,(measurePreserving_eval (fun _ : Fin r => poissonMeasure u) i).map_eq⟩
  have hs (a : Finset (Fin r)) :
      HasLaw (∑ i ∈ a, X i) (poissonMeasure (a.card*u)) (law r u) := by
    induction a using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul, poisson_zero_atom]
      refine ⟨measurable_const.aemeasurable,?_⟩
      change (law r u).map (fun _ => 0) = _
      simp [Measure.map_const]
    | @insert i a hi ih =>
      have hi' := (indep.indepFun_finsetSum_of_notMem (fun j => measurable_pi_apply j) hi).symm
      have h := hi'.hasLaw_add_poissonMeasure (eval i) ih
      simpa [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, add_mul, add_comm] using h
  have hx : (∑ i, X i) = total := by
    funext x
    simp [Finset.sum_apply, total, X]
  simpa only [hx, Finset.card_univ, Fintype.card_fin] using hs Finset.univ

/-- The joint first and second score sums agree with expectations against the
independent product measure, including their sign conventions. -/
theorem derivative_integrals (u : ℝ≥0) (f : Counts r → ℝ) :
    testFirst f u = ∫ x, f x * score₁ r (total x) u ∂(law r u) ∧
    testSecond f u = ∫ x, f x * score₂ r (total x) u ∂(law r u) := by
  constructor <;> rw [integral_eq_testMean] <;> simp only [testFirst, testSecond, testMean] <;>
    apply tsum_congr <;> intro x <;> ring

/-- Joint product Poisson likelihood score squared norms at any positive rate. -/
theorem score_sq_integrals (r : ℕ) (u : ℝ≥0) (hu : 0 < (u:ℝ)) :
    (∫ x, (score₁ r (total x) u)^2 ∂(law r u)) = (r:ℝ)/u ∧
    (∫ x, (score₂ r (total x) u)^2 ∂(law r u)) = 2*((r:ℝ)/u)^2 := by
  have h₁ := (OMA.OccupancyScores.poisson_centered_second_moment (r*u)).tsum_eq
  have h₂ := (OMA.OccupancyScores.poisson_second_score_numerator_moment (r*u)).tsum_eq
  simp only [NNReal.coe_mul, NNReal.coe_natCast] at h₁ h₂
  have push (g : ℕ → ℝ) :
      (∫ x, g (total x) ∂(law r u)) = ∫ n, g n ∂(poissonMeasure (r*u)) :=
    (total_hasLaw r u).integral_comp (f:=g) (Measurable.of_discrete.aestronglyMeasurable)
  have std₁ : (∫ x, ((total x:ℝ)-(r:ℝ)*u)^2 ∂(law r u)) = (r:ℝ)*u := by
    rw [push (fun n => ((n:ℝ)-(r:ℝ)*u)^2), integral_poissonMeasure]
    simpa only [smul_eq_mul, poissonMeasure_real_singleton, NNReal.coe_mul, NNReal.coe_natCast] using h₁
  have std₂ : (∫ x, (((total x:ℝ)-(r:ℝ)*u)^2-(total x:ℝ))^2 ∂(law r u)) = 2*((r:ℝ)*u)^2 := by
    rw [push (fun n => (((n:ℝ)-(r:ℝ)*u)^2-(n:ℝ))^2), integral_poissonMeasure]
    simpa only [smul_eq_mul, poissonMeasure_real_singleton, NNReal.coe_mul, NNReal.coe_natCast] using h₂
  have alg (n : ℕ) : (score₁ r n u)^2 = ((n:ℝ)-(r:ℝ)*u)^2/u^2 := by
    unfold score₁
    field_simp
  constructor
  · simp_rw [alg]
    rw [integral_div, std₁]
    field_simp
  · simp_rw [score₂, div_pow]
    rw [integral_div, std₂]
    field_simp
    <;> ring

/-- Polynomial growth suffices for integrability against the actual joint Poisson law. -/
theorem integrable_polygrowth {f : Counts r → ℝ} (u : ℝ≥0) (hu : 0 < (u:ℝ))
    (d : ℕ) (A : ℝ) (hf : ∀ x, |f x| ≤ A*((total x:ℝ)+1)^d) :
    Integrable f (law r u) := by
  classical
  let a := (u:ℝ)/2
  let b := (u:ℝ)+1
  have ha : 0 < a := by dsimp [a]; linarith
  have ht : (u:ℝ) ∈ Set.Ioo a b := by constructor <;> dsimp [a,b] <;> linarith
  have hb := (ha.trans ht.1).trans ht.2
  rw [← Measure.sum_smul_dirac (μ := law r u)]
  apply integrable_sum_dirac (fun x => measure_ne_top _ _)
  apply (major_summable (r:=r) A d hb.le).of_norm_bounded
  intro x
  rw [← measureReal_def, law_atom]
  have hp : 0 ≤ prob x (u:ℝ) := by
    unfold prob
    exact mul_nonneg (mul_nonneg (coefficient_nonneg x) (Real.exp_pos _).le) (pow_nonneg hu.le _)
  simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp, abs_abs, mul_comm] using
    weighted_bound d ha ht hf x

theorem memLp_two_polygrowth {f : Counts r → ℝ} (u : ℝ≥0) (hu : 0 < (u:ℝ))
    (d : ℕ) (A : ℝ) (hf : ∀ x, |f x| ≤ A*((total x:ℝ)+1)^d) :
    MemLp f 2 (law r u) := by
  apply (memLp_two_iff_integrable_sq (measurable_of_countable f).aestronglyMeasurable).mpr
  apply integrable_polygrowth u hu (d*2) (A^2)
  intro x
  simpa only [abs_of_nonneg (sq_nonneg (f x)), mul_pow, ← pow_mul, sq_abs] using
    pow_le_pow_left₀ (abs_nonneg _) (hf x) 2

private theorem cauchy {μ : Measure (Counts r)} {f g : Counts r → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x*g x ∂μ| ≤ Real.sqrt (∫ x, f x^2 ∂μ) * Real.sqrt (∫ x, g x^2 ∂μ) := by
  have e : ENNReal.ofReal (2:ℝ) = 2 := by norm_num
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (e ▸ hf) (e ▸ hg)
  calc
    _ ≤ ∫ x, ‖f x*g x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ _ := by
      simpa only [norm_mul, Real.norm_eq_abs,
        Real.rpow_two, sq_abs, Real.sqrt_eq_rpow] using h

/-- Cauchy–Schwarz bounds both actual rate derivatives, in terms of the
un-normalized second moment of the test observable f. -/
theorem derivative_norm_bounds {f : Counts r → ℝ} (u : ℝ≥0) (hu : 0 < (u:ℝ))
    (d : ℕ) (A : ℝ) (hf : ∀ x, |f x| ≤ A*((total x:ℝ)+1)^d) :
    |testFirst f u| ≤ Real.sqrt (∫ x, f x^2 ∂(law r u)) * Real.sqrt ((r:ℝ)/u) ∧
    |testSecond f u| ≤ Real.sqrt (∫ x, f x^2 ∂(law r u)) * Real.sqrt (2*((r:ℝ)/u)^2) := by
  let a := (u:ℝ)/2
  let b := (u:ℝ)+1
  have ha : 0 < a := by dsimp [a]; linarith
  have ht : (u:ℝ) ∈ Set.Ioo a b := by constructor <;> dsimp [a,b] <;> linarith
  have hl := memLp_two_polygrowth u hu d A hf
  have h₁ := memLp_two_polygrowth (r:=r) (f:=fun x => score₁ r (total x) u) u hu 1 ((r:ℝ)+1/a)
    (fun x => by simpa using score_bound r (total x) ha ht)
  have h₂ := memLp_two_polygrowth (r:=r) (f:=fun x => score₂ r (total x) u) u hu 2
    (((r:ℝ)+1/a)^2+1/a^2) (fun x => score_two_bound r (total x) ha ht)
  rw [(derivative_integrals u f).1, (derivative_integrals u f).2,
    ← (score_sq_integrals r u hu).2, ← (score_sq_integrals r u hu).1]
  exact ⟨cauchy hl h₁, cauchy hl h₂⟩

#print axioms derivative_norm_bounds
end OMA.JointPoisson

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

/-! ## EdgesFourierAddon -/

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

namespace BanicEdges
open scoped BigOperators
open Finset OMA.MultinomialSharedSteps
noncomputable section

private theorem labelSum {N n : ℕ} (x : Fin N → Fin n) (J : Fin n→ℤ×ℤ) :
    ∑ i, J (x i) = ∑ q : Fin n, countBin x q.val • J q := by
  have h := (Finset.univ : Finset (Fin N)).sum_fiberwise' x J
  simp only [Finset.sum_const] at h
  simpa [countBin,Fin.ext_iff] using h.symm

private theorem adjWord {N m : ℕ} (x : Fin N→Fin (m+3)) :
    ∑ i, adjacentLabel m (x i) =
     ((countBin x 0 : ℤ)-countBin x 1, (countBin x 0 : ℤ)-countBin x 2) := by
  rw [labelSum]
  apply Prod.ext <;> simp [adjacentLabel,Fin.sum_univ_succ,Prod.fst_sum,Prod.snd_sum,sub_eq_add_neg]

private theorem disWord {N m : ℕ} (x : Fin N→Fin (m+4)) :
    ∑ i, disjointLabel m (x i) =
     ((countBin x 0 : ℤ)-countBin x 2, (countBin x 1 : ℤ)-countBin x 3) := by
  rw [labelSum]
  apply Prod.ext <;> simp [disjointLabel,Fin.sum_univ_succ,Prod.fst_sum,Prod.snd_sum,sub_eq_add_neg]

abbrev plane := ℤ × ℤ
def coordA (z : plane) : ℝ := absZ z.1
def coordB (z : plane) : ℝ := absZ z.2

private def adjDraw {N m : ℕ} (x : Fin N → Fin (m+3)) : plane :=
  ((countBin x 0 : ℤ)-countBin x 1,(countBin x 0 : ℤ)-countBin x 2)

private def disDraw {N m : ℕ} (x : Fin N → Fin (m+4)) : plane :=
  ((countBin x 0 : ℤ)-countBin x 2,(countBin x 1 : ℤ)-countBin x 3)

def sharedMoment (N n : ℕ) (t : ℝ) (f : plane→ℝ) : ℝ :=
  walk (disjoint (n:ℝ)⁻¹) (slope (n:ℝ)⁻¹) jump f t N 0

private theorem adjMoment (N m : ℕ) (f : plane → ℝ) :
    sharedMoment N (m+3) 1 f = avg (fun x : Fin N→Fin (m+3) => f (adjDraw x)) := by
  have h := adjacent_uniform_words m N f 0
  simp only [zero_add,adjWord] at h
  simpa [sharedMoment,avg,adjDraw,Fintype.card_fun] using h

private theorem disMoment (N m : ℕ) (f : plane → ℝ) :
    sharedMoment N (m+4) 0 f = avg (fun x : Fin N→Fin (m+4) => f (disDraw x)) := by
  have h := disjoint_uniform_words m N f 0
  simp only [zero_add,disWord] at h
  simpa [sharedMoment,avg,disDraw,Fintype.card_fun] using h

private theorem symmEdge (N n a b : ℕ) : binEdge N n a b = binEdge N n b a := by
  funext x
  unfold binEdge
  rw [← neg_sub (countBin x a : ℤ) (countBin x b : ℤ), Int.natAbs_neg]

private theorem cov_adj_orientation (N m : ℕ) :
    pathCov N (m+3) 0 1 = cov (fun x : Fin N→Fin (m+3) => coordA (adjDraw x)) (fun x => coordB (adjDraw x)) := by
  let a : Fin (m+3) := ⟨0,by omega⟩
  let b : Fin (m+3) := ⟨1,by omega⟩
  let c : Fin (m+3) := ⟨2,by omega⟩
  let σ := Equiv.swap a b
  have h := cov_perm (N:=N) σ a b b c
  have cfix : σ c=c := Equiv.swap_apply_of_ne_of_ne (by simp [a,c]) (by simp [b,c])
  simp only [σ,Equiv.swap_apply_left,Equiv.swap_apply_right] at h
  change cov (binEdge N (m+3) b.val a.val) (binEdge N (m+3) a.val (σ c).val) = _ at h
  rw [cfix] at h
  change cov (binEdge N (m+3) a.val b.val) (binEdge N (m+3) b.val c.val) = _
  rw [← h, symmEdge N (m+3) a.val c.val]
  unfold binEdge coordA coordB adjDraw absZ
  simp [a,b,c]

private theorem cov_dis_orientation (N m : ℕ) :
    pathCov N (m+4) 0 2 = cov (fun x : Fin N→Fin (m+4) => coordA (disDraw x)) (fun x => coordB (disDraw x)) := by
  let a : Fin (m+4) := ⟨0,by omega⟩
  let b : Fin (m+4) := ⟨1,by omega⟩
  let c : Fin (m+4) := ⟨2,by omega⟩
  let d : Fin (m+4) := ⟨3,by omega⟩
  let σ := Equiv.swap b c
  have h := cov_perm (N:=N) σ a b c d
  have afix : σ a=a := Equiv.swap_apply_of_ne_of_ne (by simp [a,b]) (by simp [a,c])
  have dfix : σ d=d := Equiv.swap_apply_of_ne_of_ne (by simp [d,b]) (by simp [d,c])
  rw [afix,dfix] at h
  simp only [σ,Equiv.swap_apply_left,Equiv.swap_apply_right] at h
  change cov (binEdge N (m+4) a.val b.val) (binEdge N (m+4) c.val d.val) = _
  rw [← h, symmEdge N (m+4) a.val c.val, symmEdge N (m+4) b.val d.val]
  unfold binEdge coordA coordB disDraw absZ
  simp [a,b,c,d]

private theorem cov_moment {α : Type} [Fintype α] [Nonempty α] (f g : α→ℝ) :
    cov f g = avg (fun x => f x*g x) - avg f*avg g := by
  have hcard : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have expand (x : α) : (f x-avg f)*(g x-avg g) =
        f x*g x - avg f * g x - avg g * f x + avg f * avg g := by ring
  unfold cov
  simp_rw [expand]
  simp only [avg,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  field_simp
  ring

def sharedCov (N n : ℕ) (t : ℝ) : ℝ :=
  sharedMoment N n t edgeProduct - sharedMoment N n t coordA * sharedMoment N n t coordB

theorem covariance_adjacent_walk (N m : ℕ) : pathCov N (m+3) 0 1 = sharedCov N (m+3) 1 := by
  rw [cov_adj_orientation,cov_moment]
  simp only [sharedCov,adjMoment,edgeProduct,coordA,coordB]

theorem covariance_disjoint_walk (N m : ℕ) : pathCov N (m+4) 0 2 = sharedCov N (m+4) 0 := by
  rw [cov_dis_orientation,cov_moment]
  simp only [sharedCov,disMoment,edgeProduct,coordA,coordB]

#print axioms covariance_adjacent_walk
#print axioms covariance_disjoint_walk
end
end BanicEdges

namespace BanicEdges
open Finset OMA.MultinomialSharedSteps
open scoped BigOperators
noncomputable section

private def oneMean (N n:ℕ) : ℝ := avg (binEdge N n 0 1)

private theorem avg_edge_eq (N n : ℕ) (hn : 2 ≤ n) (a b : Fin n) (hab : a ≠ b) :
    avg (binEdge N n a.val b.val) = oneMean N n := by
  let v : Fin 2 → Fin n := ![a,b]
  have inj : Function.Injective v := by
    intro j k h; fin_cases j <;> fin_cases k <;> first | rfl | (simp [v,hab,Ne.symm hab] at h)
  obtain ⟨σ,hσ⟩ := realize hn v inj
  let e := (Equiv.refl (Fin N)).arrowCongr σ
  have ha : σ ((0:Fin 2).castLE hn) = a := hσ 0
  have hb : σ ((1:Fin 2).castLE hn) = b := hσ 1
  rw [← ha, ← hb, ← avg_map e]
  change avg (fun x : Fin N→Fin n => binEdge N n (σ ((0:Fin 2).castLE hn)).val
      (σ ((1:Fin 2).castLE hn)).val (fun i => σ (x i))) = _
  simp only [binEdge,perm_count]
  rfl

private theorem coordA_adj (N m : ℕ) :
    sharedMoment N (m+3) 1 coordA = oneMean N (m+3) := by
  rw [adjMoment]
  have h := avg_edge_eq N (m+3) (by omega) ⟨1,by omega⟩ ⟨0,by omega⟩ (by intro h; have hv := congrArg Fin.val h; simp at hv)
  rw [← h]
  congr 1
  funext x
  simp [coordA,adjDraw,binEdge,absZ]

private theorem coordB_adj (N m : ℕ) :
    sharedMoment N (m+3) 1 coordB = oneMean N (m+3) := by
  rw [adjMoment]
  have h := avg_edge_eq N (m+3) (by omega) ⟨2,by omega⟩ ⟨0,by omega⟩ (by intro h; have hv := congrArg Fin.val h; simp at hv)
  rw [← h]
  congr 1
  funext x
  simp [coordB,adjDraw,binEdge,absZ]

private theorem coordA_dis (N m : ℕ) :
    sharedMoment N (m+4) 0 coordA = oneMean N (m+4) := by
  rw [disMoment]
  have h := avg_edge_eq N (m+4) (by omega) ⟨2,by omega⟩ ⟨0,by omega⟩ (by intro h; have hv := congrArg Fin.val h; simp at hv)
  rw [← h]
  congr 1
  funext x
  simp [coordA,disDraw,binEdge,absZ]

private theorem coordB_dis (N m : ℕ) :
    sharedMoment N (m+4) 0 coordB = oneMean N (m+4) := by
  rw [disMoment]
  have h := avg_edge_eq N (m+4) (by omega) ⟨3,by omega⟩ ⟨1,by omega⟩ (by intro h; have hv := congrArg Fin.val h; simp at hv)
  rw [← h]
  congr 1
  funext x
  simp [coordB,disDraw,binEdge,absZ]

/-- Exact difference of adjacent and disjoint covariance for N actual labelled draws
in m+4 bins. The marginal products cancel because a single edge has the same
distribution under both endpoint walk kernels. -/
theorem covariance_difference (N m : ℕ) :
    pathCov N (m+4) 0 1 - pathCov N (m+4) 0 2 =
       sharedMoment N (m+4) 1 edgeProduct - sharedMoment N (m+4) 0 edgeProduct := by
  rw [covariance_disjoint_walk, show pathCov N (m+4) 0 1 = sharedCov N (m+4) 1 from
       covariance_adjacent_walk N (m+1)]
  unfold sharedCov
  rw [coordA_dis,coordB_dis]
  have hA : sharedMoment N (m+4) 1 coordA = oneMean N (m+4) := coordA_adj N (m+1)
  have hB : sharedMoment N (m+4) 1 coordB = oneMean N (m+4) := coordB_adj N (m+1)
  rw [hA,hB]
  ring

theorem covariance_interpolation (k m : ℕ) :
    let p := (((m+4:ℕ):ℝ))⁻¹
    pathCov (k+2) (m+4) 0 1 - pathCov (k+2) (m+4) 0 2 =
      ((k+2:ℕ):ℝ) * sharedMoment (k+1) (m+4) 0
        (fun y => if y.1=0 ∧ y.2=0 then p else 0) +
      ∫ t : ℝ in 0..1, (1-t) * (((k+2 : ℕ) : ℝ)*((k+1 : ℕ) : ℝ) *
        sharedMoment k (m+4) t (fun y => if y.1= -1 ∧ y.2= -1 then 4*p^2 else 0)) := by
  dsimp only
  rw [covariance_difference]
  unfold sharedMoment
  have h := finite_interpolation_identity (((m+4:ℕ):ℝ)⁻¹) k
  change _ - _ = _ + _
  rw [show ((0:ℤ),(0:ℤ)) = (0 : ℤ×ℤ) from rfl] at h
  linarith only [h]

#print axioms covariance_interpolation
end
end BanicEdges

namespace BanicEdges
open Finset OMA.MultinomialSharedSteps
open scoped BigOperators
noncomputable section

private theorem absZ_sq (j : ℤ) : (absZ j)^2 = (j:ℝ)^2 := by simp [absZ,sq_abs]

private theorem square_walk (p t : ℝ) (N:ℕ) (z : plane) :
    walk (disjoint p) (slope p) jump (fun w => coordA w ^2) t N z =
      coordA z ^2 + 2*p*N := by
  induction N generalizing z with
  | zero => simp [walk]
  | succ k ih =>
    rcases z with ⟨u,v⟩
    simp only [walk,step,ih]
    simp [jump,disjoint,OMA.MultinomialSharedSteps.slope,Fin.sum_univ_succ,coordA,absZ_sq]
    ring

theorem same_edge_second_moment (N m : ℕ) :
    avg (fun x : Fin N→Fin (m+3) => (binEdge N (m+3) 0 1 x)^2) =
      2*N/(m+3) := by
  have h := adjMoment N m (fun w => coordA w ^2)
  rw [sharedMoment, square_walk] at h
  rw [← symmEdge N (m+3) 1 0]
  have e : (fun x : Fin N→Fin (m+3) => (binEdge N (m+3) 1 0 x)^2) =
      (fun x => coordA (adjDraw x) ^ 2) := by funext x; simp [binEdge,adjDraw,coordA,absZ]
  rw [e, ← h]
  simp [coordA,absZ,div_eq_mul_inv]
  ring

theorem covariance_same_exact (N m : ℕ) :
    pathCov N (m+3) 0 0 = 2*N/(m+3) - (oneMean N (m+3))^2 := by
  unfold pathCov
  rw [cov_moment]
  simp only [←sq]
  rw [same_edge_second_moment]
  rfl

#print axioms covariance_same_exact
end
end BanicEdges

namespace BanicEdges
open OMA.MultinomialSharedSteps
noncomputable section

/-- Symmetric nearest-neighbor walk with holding probability 1-2p. -/
def lw (p : ℝ) (g : ℤ → ℝ) : ℕ → ℤ → ℝ
  | 0 => g
  | k+1 => fun z => (1-2*p)*lw p g k z + p*lw p g k (z+1) + p*lw p g k (z-1)

private theorem first_projection (p t : ℝ) (g : ℤ→ℝ) (N:ℕ) (z : plane) :
    walk (disjoint p) (OMA.MultinomialSharedSteps.slope p) jump (fun w => g w.1) t N z =
      lw p g N z.1 := by
  induction N generalizing z with
  | zero => rfl
  | succ N ih =>
    rcases z with ⟨u,v⟩
    simp only [walk,step,ih]
    simp [jump,disjoint,OMA.MultinomialSharedSteps.slope,Fin.sum_univ_succ,lw,sub_eq_add_neg]
    ring

private theorem coord_product (p : ℝ) (g : ℤ→ℝ) (k : ℕ) (z : ℤ) :
    lw p (fun i => (i:ℝ)*g i) (k+1) z =
      (z:ℝ)*lw p g (k+1) z + ((k+1:ℕ):ℝ)*p*(lw p g k (z+1)-lw p g k (z-1)) := by
  induction k generalizing z with
  | zero => simp [lw]; push_cast; ring
  | succ k ih =>
    conv_lhs => rw [lw]
    simp only [ih]
    simp [lw, sub_eq_add_neg, add_assoc]
    ring

private theorem diff_shift (p : ℝ) (g : ℤ→ℝ) (N : ℕ) (z : ℤ) :
    lw p g N (z+1) - lw p g N (z-1) = lw p (fun j => g (j+1)-g (j-1)) N z := by
  induction N generalizing z with
  | zero => rfl
  | succ N ih =>
    simp only [lw, ← ih]
    ring

private def signR (i : ℤ) : ℝ := if 0 < i then 1 else if i < 0 then -1 else 0

private theorem absZ_sign (i : ℤ) : (i:ℝ)*signR i = absZ i := by
  by_cases h : 0 < i
  · simp [signR,h,absZ,abs_of_pos h]
  · by_cases h' : i < 0
    · simp [signR,h,h',absZ,abs_of_neg h']
    · have : i=0 := by omega
      simp [this,absZ]

private def originWeights (j : ℤ) : ℝ := if j=0 then 2 else if j=1 ∨ j= -1 then 1 else 0

private theorem sign_diff (i : ℤ) : signR (i+1) - signR (i-1) = originWeights i := by
  simp only [signR,originWeights]
  split_ifs <;> norm_num <;> omega

private theorem exact_abs_mean (p : ℝ) (k:ℕ) :
    lw p absZ (k+1) 0 = ((k+1:ℕ):ℝ)*p*lw p originWeights k 0 := by
  have h := coord_product p signR k 0
  simp only [Int.cast_zero,zero_mul,zero_add, absZ_sign] at h
  have hdiff := diff_shift p signR k 0
  simp only [sign_diff, zero_add] at hdiff
  rw [hdiff] at h
  exact h

/-- First absolute moment of one original bin-count edge is controlled by the
three local masses -1, 0, 1 at the preceding time. -/
theorem original_mean_local (k m : ℕ) :
    oneMean (k+1) (m+3) = ((k+1:ℕ):ℝ) * ((m+3:ℕ):ℝ)⁻¹ *
      lw (((m+3:ℕ):ℝ)⁻¹) originWeights k 0 := by
  rw [← coordA_adj]
  unfold sharedMoment coordA
  rw [first_projection]
  exact exact_abs_mean _ k

#print axioms original_mean_local
end
end BanicEdges

namespace BanicEdges
noncomputable section

private def pt (h j : ℤ) : ℝ := if j=h then 1 else 0
def localMass (p : ℝ) (k : ℕ) (h : ℤ) : ℝ := lw p (pt h) k 0

private theorem combine_lw (p a b c : ℝ) (f g h : ℤ → ℝ) (N:ℕ) (z:ℤ) :
    lw p (fun j => a*f j+b*g j+c*h j) N z =
      a*lw p f N z + b*lw p g N z + c*lw p h N z := by
  induction N generalizing z with
  | zero => rfl
  | succ k ih => simp only [lw,ih]; ring

private theorem reflect_lw (p : ℝ) (f : ℤ → ℝ) (N:ℕ) (z:ℤ) :
    lw p (fun j => f (-j)) N z = lw p f N (-z) := by
  induction N generalizing z with
  | zero => rfl
  | succ k ih =>
    simp only [lw,ih]
    rw [show -(z+1)= -z-1 by omega,show -(z-1)= -z+1 by omega]
    ring

private theorem localMass_reflection (p : ℝ) (N:ℕ) (j:ℤ) :
    localMass p N (-j) = localMass p N j := by
  have r := reflect_lw p (pt j) N 0
  have e : (fun k => pt j (-k)) = pt (-j) := by
    funext k; simp [pt, neg_eq_iff_eq_neg]
  simpa [e,localMass] using r

private theorem split_origin (p : ℝ) (k : ℕ) :
    lw p originWeights k 0 = 2*(localMass p k 0+localMass p k 1) := by
  have e : originWeights = fun x => 2*pt 0 x + 1*pt 1 x + 1*pt (-1) x := by
    funext x; simp only [originWeights,pt]; split_ifs <;> norm_num <;> omega
  rw [e,combine_lw]
  change 2 * localMass p k 0 + 1 * localMass p k 1 + 1 * localMass p k (-1) = _
  rw [localMass_reflection p k 1]
  ring

/-- Exact discrete Tanaka identity: the edge mean depends only on the two central
masses in the finite N-1-step marginal difference law. -/
theorem mean_two_local_masses (k m : ℕ) :
    let p := ((m+3:ℕ):ℝ)⁻¹
    oneMean (k+1) (m+3) = 2*((k+1:ℕ):ℝ)*p*(localMass p k 0 + localMass p k 1) := by
  dsimp only
  rw [original_mean_local,split_origin]
  ring

#print axioms mean_two_local_masses
end
end BanicEdges

namespace BanicEdges
open MeasureTheory Real
noncomputable section

def fourierAvg (f : ℝ → ℝ) : ℝ := (∫ x in -Real.pi..Real.pi, f x) / (2*Real.pi)
def marginalSymbol (p x : ℝ) : ℝ := 1-2*p*(1-Real.cos x)
def marginalCoeff (p : ℝ) (N:ℕ) (q:ℤ) : ℝ :=
  fourierAvg (fun θ => Real.cos ((q:ℝ)*θ) * marginalSymbol p θ ^ N)

private theorem int_cos_zero (q : ℤ) (hq : q ≠ 0) :
    (∫ x in -Real.pi..Real.pi, Real.cos ((q:ℝ)*x)) = 0 := by
  cases q with
  | ofNat n =>
    cases n with
    | zero => contradiction
    | succ n => simpa using OMA.MultinomialDiscreteFourier.integral_cos_nat_succ n
  | negSucc n =>
    have eq (x : ℝ) : Real.cos (((Int.negSucc n : ℤ) : ℝ)*x) =
        Real.cos (((n+1:ℕ):ℝ)*x) := by
      rw [← Real.cos_neg (((n+1:ℕ):ℝ)*x)]
      congr 1
      simp [Int.negSucc_eq]
      ring
    simp_rw [eq]
    exact OMA.MultinomialDiscreteFourier.integral_cos_nat_succ n

private lemma coeff_zero (p : ℝ) (q : ℤ) : marginalCoeff p 0 q = if q=0 then 1 else 0 := by
  by_cases h : q=0
  · subst q
    simp [marginalCoeff,fourierAvg]
    field_simp
    ring
  · simp [marginalCoeff,fourierAvg,h,int_cos_zero q h]

private lemma fft_linear3 (a b c : ℝ) (f g h : ℝ→ℝ) (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) :
    fourierAvg (fun t => a*f t+b*g t+c*h t) =
      a*fourierAvg f + b*fourierAvg g + c*fourierAvg h := by
  let I (u : ℝ→ℝ) := IntervalIntegrable u volume (-Real.pi) Real.pi
  have ia : I (fun x => a*f x) := (hf.const_mul a).intervalIntegrable _ _
  have ib : I (fun x => b*g x) := (hg.const_mul b).intervalIntegrable _ _
  have ic : I (fun x => c*h x) := (hh.const_mul c).intervalIntegrable _ _
  unfold fourierAvg
  rw [intervalIntegral.integral_add (ia.add ib) ic,
      intervalIntegral.integral_add ia ib]
  simp only [intervalIntegral.integral_const_mul]
  ring

private theorem coeff_succ (p:ℝ) (N:ℕ) (q : ℤ) :
    marginalCoeff p (N+1) q =
      (1-2*p)*marginalCoeff p N q + p*marginalCoeff p N (q+1) +
      p*marginalCoeff p N (q-1) := by
  let F := fun (j : ℤ) (x : ℝ) => Real.cos ((j:ℝ)*x) * marginalSymbol p x ^ N
  have hc (j:ℤ) : Continuous (F j) := by dsimp [F,marginalSymbol]; fun_prop
  have addcos (x : ℝ) : Real.cos (((q+1:ℤ):ℝ)*x) + Real.cos (((q-1:ℤ):ℝ)*x) =
      2*Real.cos ((q:ℝ)*x)*Real.cos x := by
    push_cast
    rw [add_mul,sub_mul,one_mul,Real.cos_add,Real.cos_sub]
    ring
  change fourierAvg _ = (1-2*p)*fourierAvg (F q) + p*fourierAvg (F (q+1)) + p*fourierAvg (F (q-1))
  rw [←fft_linear3 _ _ _ _ _ _ (hc _) (hc _) (hc _)]
  congr 1
  funext x
  dsimp [F]
  rw [pow_succ]
  unfold marginalSymbol
  linear_combination -p * (1-2*p*(1-Real.cos x))^N * addcos x

private theorem lw_coeff (p : ℝ) (N:ℕ) (q z : ℤ) :
    lw p (pt q) N z = marginalCoeff p N (z-q) := by
  induction N generalizing z with
  | zero =>
    rw [coeff_zero]; simp [lw,pt,sub_eq_zero]
  | succ N ih =>
    rw [coeff_succ]
    simp only [lw,ih,show z+1-q=z-q+1 by omega,show z-1-q=z-q-1 by omega]

/-- Exact Fourier coefficient at displacement q for the finite marginal walk. -/
theorem localMass_fourier (p : ℝ) (N:ℕ) (q : ℤ) :
    localMass p N q = fourierAvg (fun θ =>
      Real.cos ((q:ℝ)*θ)*(1-2*p*(1-Real.cos θ))^N) := by
  unfold localMass
  rw [lw_coeff]
  simp [marginalCoeff,marginalSymbol,neg_mul]

theorem mean_finite_fourier (k m : ℕ) :
    let p := ((m+3:ℕ):ℝ)⁻¹
    oneMean (k+1) (m+3) = 2*((k+1:ℕ):ℝ)*p*
      (fourierAvg (fun θ => marginalSymbol p θ^k) +
       fourierAvg (fun θ => Real.cos θ * marginalSymbol p θ^k)) := by
  dsimp only
  rw [mean_two_local_masses]
  rw [localMass_fourier,localMass_fourier]
  simp [marginalSymbol]

#print axioms localMass_fourier
#print axioms mean_finite_fourier
end
end BanicEdges

/-! ## OriginalVarianceReconstructionAddon -/

namespace BanicEdges
open OMA.MultinomialSharedSteps
noncomputable section

/-- The exact disjoint-pair Fourier identity, with its left side expressed in terms
of the original labelled multinomial sample rather than the auxiliary walk. -/
theorem original_disjoint_fourier (k m : ℕ) :
    let p := ((m+4 : ℕ) : ℝ)⁻¹
    (2*Real.pi)^2 * pathCov (k+1) (m+4) 0 2 =
      ∫ r : ℝ in -Real.pi..Real.pi, ∫ s : ℝ in -Real.pi..Real.pi,
        -4*p^2*((k+1 : ℕ):ℝ)*∫ u : ℝ in 0..1,
          (1-2*p*(1-Real.cos r)-2*p*(1-Real.cos s)+
            u*((2*p*(1-Real.cos r))*(2*p*(1-Real.cos s))))^k := by
  dsimp only
  rw [covariance_disjoint_walk]
  exact disjoint_covariance_integral _ _

/-- The original open-chain variance in terms of the marginal Fourier mean
and the two endpoint laws of the common finite walk, for all N≥1 and n≥4. -/
theorem original_variance_fourier_walk (k m : ℕ) :
    let N := k+1
    let n := m+4
    let p := (n:ℝ)⁻¹
    let M := 2*(N:ℝ)*p*(
      fourierAvg (fun θ => marginalSymbol p θ^k) +
      fourierAvg (fun θ => Real.cos θ*marginalSymbol p θ^k))
    officialVariance N n =
      ((n-1:ℕ):ℝ)*(2*(N:ℝ)/(n:ℝ)-M^2) +
      2*((n-2:ℕ):ℝ)*sharedCov N n 1 +
      ((n-2:ℕ):ℝ)*((n-3:ℕ):ℝ)*sharedCov N n 0 := by
  dsimp only
  rw [official_variance_decomposition, covariance_disjoint_walk,
    show pathCov (k+1) (m+4) 0 1 = sharedCov (k+1) (m+4) 1 from
      covariance_adjacent_walk (k+1) (m+1),
    show pathCov (k+1) (m+4) 0 0 = 2*((k+1:ℕ):ℝ)/((m+4:ℕ):ℝ) -
      oneMean (k+1) (m+4)^2 from by
      simpa only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one, add_assoc,
        show (1:ℝ)+3=4 by norm_num] using covariance_same_exact (k+1) (m+1)]
  have hM := mean_finite_fourier k (m+1)
  dsimp only at hM
  rw [show oneMean (k+1) (m+4) = _ from hM]

#print axioms original_disjoint_fourier
#print axioms original_variance_fourier_walk
end
end BanicEdges

/-! ## PoissonEdgeMix -/

namespace OMA.PoissonEdgeMix
open MeasureTheory ProbabilityTheory OMA.MultinomialSharedSteps
open scoped NNReal BigOperators

noncomputable def wt (s : ℝ) (i : Fin 6) := disjoint (1/4) i+s*MultinomialSharedSteps.slope (1/4) i

lemma wt_nonneg {s : ℝ} (h : s ∈ Set.Icc (0:ℝ) 1) (i : Fin 6) : 0 ≤ wt s i := by
  fin_cases i <;> norm_num [wt,disjoint,MultinomialSharedSteps.slope] <;> linarith [h.1,h.2]

lemma wt_mass (s : ℝ) : ∑ i, wt s i = 1 := by
  simp [wt,disjoint,MultinomialSharedSteps.slope,Fin.sum_univ_succ]
  ring

noncomputable def avg (s : ℝ) (m : ℕ) (f : ℤ × ℤ → ℝ) :=
  walk (disjoint (1/4)) (MultinomialSharedSteps.slope (1/4)) jump f s m (0,0)

def hit (j : ℤ) (y : ℤ × ℤ) : ℝ := if y.1 = j ∧ y.2 = j then 1 else 0

lemma hit_range (j : ℤ) (y : ℤ × ℤ) : 0 ≤ hit j y ∧ hit j y ≤ 1 := by
  simp [hit];split_ifs <;> norm_num

lemma walk_unit_range {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (m : ℕ)
    (f : ℤ × ℤ → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (x : ℤ × ℤ) :
    0 ≤ walk (disjoint (1/4)) (MultinomialSharedSteps.slope (1/4)) jump f s m x ∧
      walk (disjoint (1/4)) (MultinomialSharedSteps.slope (1/4)) jump f s m x ≤ 1 := by
  induction m generalizing x with
  | zero => exact hf x
  | succ m ih =>
    change 0 ≤ ∑ i, wt s i * walk _ _ jump f s m (x+jump i) ∧
      (∑ i, wt s i * walk _ _ jump f s m (x+jump i)) ≤ 1
    constructor
    · exact Finset.sum_nonneg fun i _ => mul_nonneg (wt_nonneg hs i) (ih _).1
    · calc
        _ ≤ ∑ i, wt s i * 1 := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (ih _).2 (wt_nonneg hs i)
        _ = 1 := by simpa using wt_mass s

lemma avg_hit_range {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (m : ℕ) (j : ℤ) :
    0 ≤ avg s m (hit j) ∧ avg s m (hit j) ≤ 1 :=
  walk_unit_range hs m (hit j) (hit_range j) _

lemma avg_scale {s c : ℝ} {f : ℤ × ℤ → ℝ} (m : ℕ) :
    avg s m (fun x => c*f x) = c*avg s m f := by
  suffices h : ∀ x, walk (disjoint (1/4)) (MultinomialSharedSteps.slope (1/4)) jump (fun x => c*f x) s m x =
      c*walk (disjoint (1/4)) (MultinomialSharedSteps.slope (1/4)) jump f s m x from h _
  induction m with
  | zero => exact fun _ => rfl
  | succ m ih => intro x; simp only [walk,funext ih,step_count]

/-- The actual Poisson mass, at the total count before marking. -/
noncomputable def μ (r : ℝ≥0) (k : ℕ) : ℝ := (poissonMeasure r).real {k}

lemma mass_zero_le (r : ℝ≥0) (k : ℕ) : 0 ≤ μ r k := measureReal_nonneg

lemma mass_hasSum (r : ℝ≥0) : HasSum (μ r) 1 := by
  change HasSum (fun k => (poissonMeasure r).real {k}) 1
  simpa only [poissonMeasure_real_singleton] using hasSum_one_poissonMeasure r

lemma mass_shift (r : ℝ≥0) (k : ℕ) : μ r (k+1)*((k+1:ℕ):ℝ) = (r:ℝ)*μ r k := by
  rw [μ,μ,poissonMeasure_real_singleton,poissonMeasure_real_singleton,Nat.factorial_succ,pow_succ]
  have h1 : (k.factorial:ℝ) ≠ 0 := by positivity
  have h2 : ((k+1:ℕ):ℝ) ≠ 0 := by positivity
  push_cast
  field_simp <;> ring

noncomputable def poissonHit (r : ℝ≥0) (s : ℝ) (j : ℤ) : ℝ :=
  ∑' m : ℕ, μ r m * avg s m (hit j)

lemma poisson_hit_summable (r : ℝ≥0) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (j : ℤ) :
    Summable (fun m => μ r m * avg s m (hit j)) := by
  apply Summable.of_nonneg_of_le _ _ (mass_hasSum r).summable
  · intro m;exact mul_nonneg (mass_zero_le r m) (avg_hit_range hs m j).1
  · intro m;exact mul_le_of_le_one_right (mass_zero_le r m) (avg_hit_range hs m j).2

lemma exchange_hit (r : ℝ≥0) (j : ℤ) :
    HasSum (fun m : ℕ => μ r m * ∫ s : ℝ in 0..1, (1-s)*avg s m (hit j))
      (∫ s : ℝ in 0..1, (1-s)*poissonHit r s j) := by
  let f (m : ℕ) (s : ℝ) := μ r m * ((1-s)*avg s m (hit j))
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ:=volume) (a:=0) (b:=1) (F:=f) (f:=fun s => (1-s)*poissonHit r s j)
    (fun m _ => μ r m)
  have hm (m : ℕ) : Continuous (f m) :=
    continuous_const.mul ((continuous_const.sub continuous_id).mul
      (walk_continuous (disjoint (1/4)) (MultinomialSharedSteps.slope (1/4)) jump (hit j) m (0,0)))
  have hbound (m : ℕ) : ∀ᵐ s : ℝ, s ∈ Set.uIoc (0:ℝ) 1 → ‖f m s‖ ≤ μ r m := by
    apply ae_of_all;intro s hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    obtain ⟨h₁,h₂⟩ := avg_hit_range (show s ∈ Set.Icc 0 1 from ⟨hs.1.le,hs.2⟩) m j
    have hs' : 0 ≤ 1-s := by linarith [hs.2]
    have hpos : 0 ≤ f m s := mul_nonneg (mass_zero_le r m) (mul_nonneg hs' h₁)
    rw [Real.norm_eq_abs,abs_of_nonneg hpos]
    exact mul_le_of_le_one_right (mass_zero_le r m) (mul_le_one₀ (by linarith [hs.1]) h₁ h₂)
  have hlim : ∀ᵐ t : ℝ, t ∈ Set.uIoc (0:ℝ) 1 →
      HasSum (fun n => f n t) ((1-t)*poissonHit r t j) := by
    apply ae_of_all;intro s hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hz := (poisson_hit_summable r (show s ∈ Set.Icc 0 1 from ⟨hs.1.le,hs.2⟩) j).hasSum.mul_left (1-s)
    simpa only [f,poissonHit,mul_left_comm] using hz
  have hh := h (fun m => (hm m).aestronglyMeasurable) hbound
    (ae_of_all _ fun _ _ => (mass_hasSum r).summable) intervalIntegrable_const hlim
  simpa only [f,intervalIntegral.integral_const_mul] using hh

#print axioms exchange_hit
lemma avg_gain (m : ℕ) :
    avg 1 (m+2) edgeProduct - avg 0 (m+2) edgeProduct =
    (((m+2:ℕ):ℝ)/4) * avg 0 (m+1) (hit 0) +
      (((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)/4) * ∫ s : ℝ in 0..1, (1-s)*avg s m (hit (-1)) := by
  have h := finite_interpolation_identity (1/4) m
  have f0 : (fun y : ℤ × ℤ => if y.1=0 ∧ y.2=0 then (1/4 : ℝ) else 0) =
      fun y => (1/4 : ℝ)*hit 0 y := by funext y; simp [hit]
  have f1 : (fun y : ℤ × ℤ => if y.1 = -1 ∧ y.2 = -1 then (4*(1/4)^2 : ℝ) else 0) =
      fun y => (1/4 : ℝ)*hit (-1) y := by funext y;simp [hit];split_ifs <;> norm_num
  rw [f0,f1] at h
  change avg 1 (m+2) edgeProduct = avg 0 (m+2) edgeProduct +
      _ * avg 0 (m+1) (fun y => (1/4 : ℝ)*hit 0 y) +
      ∫ t : ℝ in 0..1, (1-t)*((((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)) *
        avg t m (fun y => (1/4 : ℝ)*hit (-1) y)) at h
  simp_rw [avg_scale] at h
  have hfun : (fun t : ℝ => (1-t)*((((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)) *
      ((1/4)*avg t m (hit (-1))))) =
      fun t => (((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)/4) * ((1-t)*avg t m (hit (-1))) := by
    funext;ring
  rw [show (∫ t : ℝ in 0..1, (1-t)*((((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)) *
      ((1/4)*avg t m (hit (-1))))) = (((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)/4) *
      ∫ t : ℝ in 0..1,(1-t)*avg t m (hit (-1)) from
      congrArg (fun f : ℝ → ℝ => ∫ t : ℝ in 0..1, f t) hfun |>.trans
        (intervalIntegral.integral_const_mul _ _)] at h
  linarith

def pad (k : ℕ) (f : ℕ → ℝ) (n : ℕ) := if n < k then 0 else f (n-k)

lemma pad_hasSum {f : ℕ → ℝ} {a : ℝ} (k : ℕ) (h : HasSum f a) : HasSum (pad k f) a := by
  have hz : ∑ i ∈ Finset.range k, pad k f i = 0 :=
    Finset.sum_eq_zero (fun i hi => by simp [pad,Finset.mem_range.mp hi])
  rw [←hasSum_nat_add_iff' k,hz,sub_zero]
  simpa [pad] using h

/-- Exact covariance gain under Poisson marking. The count of all proposed draws
has the actual Poisson distribution of mean r; the intensity per affected bin is r/4. -/
theorem poisson_gain (r : ℝ≥0) :
    HasSum (fun m => μ r m*(avg 1 m edgeProduct - avg 0 m edgeProduct))
      (((r:ℝ)/4)*poissonHit r 0 0 +
        ((r:ℝ)^2/4)*(∫ s : ℝ in 0..1, (1-s)*poissonHit r s (-1))) := by
  let A (m : ℕ) := ((r:ℝ)/4)*(μ r m * avg 0 m (hit 0))
  let B (m : ℕ) := ((r:ℝ)^2/4)*(μ r m * ∫ s : ℝ in 0..1, (1-s)*avg s m (hit (-1)))
  have hA : HasSum A (((r:ℝ)/4)*poissonHit r 0 0) :=
    (poisson_hit_summable r (show (0:ℝ) ∈ Set.Icc 0 1 by simp) 0).hasSum.mul_left _
  have hB : HasSum B (((r:ℝ)^2/4)*(∫ s : ℝ in 0..1, (1-s)*poissonHit r s (-1))) :=
    (exchange_hit r (-1)).mul_left _
  have hs := (pad_hasSum 1 hA).add (pad_hasSum 2 hB)
  convert hs using 1
  funext n
  rcases n with _ | _ | m
  · simp [avg,walk,edgeProduct,absZ,pad]
  · have hz := mass_shift r 0
    norm_num [avg,walk,step,jump,edgeProduct,hit,absZ,Fin.sum_univ_succ,disjoint,
      MultinomialSharedSteps.slope,A,pad] at * <;> linarith
  · change μ r (m+2) * (avg 1 (m+2) edgeProduct - avg 0 (m+2) edgeProduct) =
      pad 1 A (m+2)+pad 2 B (m+2)
    rw [avg_gain]
    simp only [pad,show ¬ m+2<1 by omega,show ¬ m+2<2 by omega, ite_false,
      show m+2-1=m+1 by omega,show m+2-2=m by omega,A,B]
    have h₁ := mass_shift r (m+1)
    have h₂ := mass_shift r m
    linear_combination (avg 0 (m+1) (hit 0)/4)*h₁ +
      (((m+1:ℕ):ℝ)/4*(∫ s : ℝ in 0..1,(1-s)*avg s m (hit (-1))))*h₁ +
      ((r:ℝ)/4*(∫ s : ℝ in 0..1,(1-s)*avg s m (hit (-1))))*h₂

#print axioms poisson_gain

end OMA.PoissonEdgeMix

/-! ## SkellamEdge -/

namespace OMA.SkellamEdge

open MeasureTheory Set Filter Real
open scoped Topology Interval

noncomputable def phi (t x : ℝ) := Real.exp (-2*t*(1-Real.cos x))
noncomputable def avg (f : ℝ → ℝ) : ℝ := (∫ x : ℝ in -Real.pi..Real.pi, f x)/(2*Real.pi)
noncomputable def p0 (t : ℝ) : ℝ := avg (phi t)
noncomputable def p1 (t : ℝ) : ℝ := avg (fun x => Real.cos x * phi t x)
noncomputable def w (t : ℝ) : ℝ := p0 t + p1 t
noncomputable def bracket (t : ℝ) : ℝ := 2-(4*t*(w t)^2 + 2*(p0 t)^2)

theorem phi_le_one {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : phi t x ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  have hx : 0 ≤ 1-Real.cos x := sub_nonneg.mpr (Real.cos_le_one _)
  nlinarith [mul_nonneg ht hx]

theorem phi_t_deriv (t x : ℝ) :
    HasDerivAt (fun s => phi s x) (-2*(1-Real.cos x)*phi t x) t := by
  have h := (((hasDerivAt_id t).const_mul (-2)).mul_const (1-Real.cos x)).exp
  convert! h using 1 <;> simp [phi] <;> ring

theorem avg_weight_deriv (f : ℝ → ℝ) (hf : Continuous f) (B : ℝ) (hfB : ∀ x, |f x| ≤ B)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => avg (fun x => f x*phi s x))
      (avg (fun x => f x * (-2*(1-Real.cos x)*phi t x))) t := by
  let F (s x : ℝ) := f x * phi s x
  let G (s x : ℝ) := f x * (-2*(1-Real.cos x)*phi s x)
  have hF (s : ℝ) : Continuous (F s) := by unfold F phi; fun_prop
  have hG (s : ℝ) : Continuous (G s) := by unfold G phi; fun_prop
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=volume) (a := -Real.pi) (b := Real.pi) (F := F) (F' := G)
    (s := Ioi (0:ℝ)) (bound := fun _ => 4*B) (Ioi_mem_nhds ht)
    (Filter.Eventually.of_forall fun s => (hF s).aestronglyMeasurable)
    ((hF t).intervalIntegrable _ _) (hG t).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x _ s hs => by
      have hpos := Real.exp_pos (-2*s*(1-Real.cos x))
      have hu := phi_le_one (le_of_lt hs) x
      have hw := Real.cos_le_one x
      have hl := Real.neg_one_le_cos x
      have hk : 0 ≤ 1-Real.cos x := by linarith
      simp only [G,Real.norm_eq_abs, abs_mul, abs_of_nonneg hk,
        abs_of_nonneg (show 0 ≤ phi s x from le_of_lt hpos)]
      norm_num
      nlinarith [hfB x, abs_nonneg (f x),mul_nonneg (abs_nonneg (f x)) hk,
        mul_nonneg (abs_nonneg (f x)) (show 0 ≤ 1+Real.cos x by linarith),
        mul_nonneg (mul_nonneg (abs_nonneg (f x)) hk) (sub_nonneg.mpr hu)]))
    (intervalIntegrable_const) (Filter.Eventually.of_forall fun x _ s _ =>
      (phi_t_deriv s x).const_mul (f x))
  exact h.2.div_const _

theorem avg_sum (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    avg (fun x => f x+g x) = avg f + avg g := by
  simp only [avg, intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),add_div]

theorem avg_scale (c : ℝ) (f : ℝ → ℝ) : avg (fun x => c*f x) = c*avg f := by
  unfold avg
  rw [intervalIntegral.integral_const_mul]
  ring

theorem p0_deriv {t : ℝ} (ht : 0 < t) : HasDerivAt p0 (2*(p1 t-p0 t)) t := by
  have h := avg_weight_deriv (fun _ => (1:ℝ)) continuous_const 1 (by simp) ht
  simp only [one_mul] at h
  change HasDerivAt p0 _ t at h
  apply h.congr_deriv
  have hs (x : ℝ) : -2*(1-Real.cos x)*phi t x =
      2*(Real.cos x*phi t x)+ (-2)*phi t x := by ring
  simp_rw [hs]
  rw [avg_sum _ _ (by unfold phi;fun_prop) (by unfold phi;fun_prop), avg_scale,avg_scale]
  unfold p0 p1
  ring

theorem w_as_avg (t : ℝ) :
    w t = avg (fun x => (1+Real.cos x)*phi t x) := by
  simp_rw [add_mul, one_mul]
  rw [avg_sum _ _ (by unfold phi; fun_prop) (by unfold phi;fun_prop)]
  rfl

theorem ibp (t : ℝ) : 2*t*avg (fun x => (Real.sin x)^2*phi t x) = p1 t := by
  let integrand (x : ℝ) := Real.cos x * phi t x + (-2*t)*((Real.sin x)^2*phi t x)
  have deriv (x : ℝ) : HasDerivAt (fun x => Real.sin x*phi t x) (integrand x) x := by
    have dphi := ((((Real.hasDerivAt_cos x).const_sub 1).const_mul (-2*t))).exp
    convert! (Real.hasDerivAt_sin x).mul dphi using 1 <;> simp [integrand,phi] <;> ring
  have hc : Continuous integrand := by unfold integrand phi;fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x (_ : x ∈ Set.uIcc (-Real.pi) Real.pi) => deriv x) (hc.intervalIntegrable _ _)
  simp [Real.sin_pi] at h
  have hz : avg integrand = 0 := by simp [avg, h]
  unfold integrand at hz
  rw [avg_sum _ _ (by unfold phi;fun_prop) (by unfold phi;fun_prop),avg_scale] at hz
  dsimp only [p1]
  linarith

theorem w_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt w (-2*avg (fun x => (Real.sin x)^2*phi t x)) t := by
  have hw := avg_weight_deriv (fun x => 1+Real.cos x) (by fun_prop) 2
    (fun x => by rw [abs_of_nonneg (by linarith [Real.neg_one_le_cos x])]; linarith [Real.cos_le_one x]) ht
  simp_rw [←w_as_avg] at hw
  apply hw.congr_deriv
  have h (x : ℝ) : (1+Real.cos x)*(-2*(1-Real.cos x)*phi t x) =
    -2*((Real.sin x)^2*phi t x) := by
    rw [Real.sin_sq];ring
  simp_rw [h]
  exact avg_scale _ _

theorem bracket_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt bracket (4*(p0 t - p1 t)^2) t := by
  have h := ((((hasDerivAt_id t).const_mul 4).mul ((w_deriv ht).pow 2)).add
    (((p0_deriv ht).pow 2).const_mul 2))
  apply (h.const_sub 2).congr_deriv
  dsimp
  have hi := ibp t
  unfold w
  linear_combination (8*(p0 t+p1 t))*hi

theorem bracket_mono : MonotoneOn bracket (Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
  · exact fun t ht => (bracket_deriv ht).continuousAt.continuousWithinAt
  · exact fun t ht => (bracket_deriv (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have hv : 0 < t := interior_subset ht
    rw [(bracket_deriv hv).deriv]
    positivity

#print axioms bracket_deriv
#print axioms bracket_mono

end OMA.SkellamEdge

/-! ## SkellamGaussian -/

namespace OMA.SkellamEdge

open Real Set Filter MeasureTheory
open scoped Topology Interval

noncomputable def gauss (x : ℝ) := Real.exp (-(x^2))
noncomputable def cut (R : ℝ) : ℝ := ∫ x : ℝ in -R..R, gauss x

theorem cut_nonneg {R : ℝ} (hR : 0 ≤ R) : 0 ≤ cut R :=
  intervalIntegral.integral_nonneg (by linarith) (fun _ _ => (Real.exp_pos _).le)

theorem cut_limit : Tendsto cut atTop (𝓝 (Real.sqrt Real.pi)) := by
  have hi : Integrable gauss := by
    unfold gauss
    simpa using (integrable_exp_neg_mul_sq (b:=1) zero_lt_one)
  have h := intervalIntegral_tendsto_integral (μ:=volume) (f:=gauss) hi
    tendsto_neg_atTop_atBot (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
  have hv : (∫ x : ℝ, gauss x) = Real.sqrt Real.pi := by
    simpa [gauss] using integral_gaussian (1:ℝ)
  rw [hv] at h
  exact h

/-- A cutoff lower bound on the rescaled tie plus next-neighbor probabilities
that uses only cos(x) ≥ 1-x²/2. -/
theorem lower_cut {R u : ℝ} (hR : 0 ≤ R) (hu : 0 < u) (hsmall : R/u ≤ 1) :
    ((2-(R/u)^2/2)*cut R)/(2*Real.pi) ≤ u*w (u^2) := by
  let d := R/u
  have hd : 0 ≤ d := div_nonneg hR hu.le
  have hp : d ≤ Real.pi := by dsimp only [d]; linarith [Real.two_le_pi]
  have hd' : 0 ≤ 2-d^2/2 := by nlinarith [mul_nonneg hd (show 0 ≤ 1-d from sub_nonneg.mpr hsmall),sq_nonneg (1-d)]
  let f : ℝ → ℝ := fun x => (1+Real.cos x)*phi (u^2) x
  have fc : Continuous f := by unfold f phi; fun_prop
  have fn (x : ℝ) : 0 ≤ f x := mul_nonneg (by linarith [Real.neg_one_le_cos x]) (Real.exp_pos _).le
  have less (x : ℝ) (hx : x ∈ Icc (-d) d) :
      (2-d^2/2)*gauss (u*x) ≤ f x := by
    have xx : x^2 ≤ d^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ d+x by linarith [hx.1])]
    have hh := Real.one_sub_sq_div_two_le_cos (x:=x)
    have he : gauss (u*x) ≤ phi (u^2) x := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hh)]
    exact mul_le_mul (by linarith) he (Real.exp_pos _).le (by linarith [Real.neg_one_le_cos x])
  have h1 := intervalIntegral.integral_mono_on (μ:=volume) (a := -d) (b := d)
    (f:=fun x => (2-d^2/2)*gauss (u*x)) (g:=f) (by linarith)
    ((show Continuous (fun x : ℝ => (2-d^2/2)*gauss (u*x)) by unfold gauss;fun_prop).intervalIntegrable _ _)
    (fc.intervalIntegrable _ _) less
  have h2 := intervalIntegral.integral_mono_interval (a := -d) (b := d) (c := -Real.pi) (d := Real.pi)
    (f:=f) (μ:=volume) (by linarith) (by linarith) hp
    (Filter.Eventually.of_forall fn) (fc.intervalIntegrable _ _)
  have hx : u*d = R := by dsimp [d];field_simp
  have hh := h1.trans h2
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left gauss hu.ne',
    mul_neg, hx] at hh
  rw [w_as_avg,avg]
  change ((2-d^2/2)*cut R)/(2*Real.pi) ≤ u*((∫ x : ℝ in -Real.pi..Real.pi,f x)/(2*Real.pi))
  dsimp only [smul_eq_mul] at hh
  change (2 - d^2/2) * (u⁻¹ * cut R) ≤ _ at hh
  have hfinal := mul_le_mul_of_nonneg_left hh hu.le
  calc
    _ = (u*((2-d^2/2)*(u⁻¹*cut R)))/(2*Real.pi) := by field_simp
    _ ≤ _ := by rw [←mul_div_assoc]; exact div_le_div_of_nonneg_right hfinal (by positivity)

theorem bracket_le_gaussian {t : ℝ} (ht : 0 < t) :
    bracket t ≤ 2-4/Real.pi := by
  have cutBound (R : ℝ) (hR : 0 ≤ R) : bracket t ≤ 2 - 4*(cut R / Real.pi)^2 := by
    let L := fun u : ℝ => ((2-(R/u)^2/2)*cut R)/(2*Real.pi)
    have hlim : Tendsto L atTop (𝓝 (cut R / Real.pi)) := by
      have hs : Tendsto (fun u : ℝ => R/u) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
      have hh := (((tendsto_const_nhds (x:=(2:ℝ))).sub ((hs.pow 2).div_const 2)).mul_const (cut R)).div_const (2*Real.pi)
      convert! hh using 1
      simp
      field_simp
    have hle : ∀ᶠ u : ℝ in atTop, bracket t ≤ 2-4*(L u)^2 := by
      filter_upwards [eventually_ge_atTop (max (max t 1) R)] with u hu
      have hu1 : 1 ≤ u := le_trans (le_trans (le_max_right t 1) (le_max_left _ _)) hu
      have hup : 0 < u := by linarith
      have hRu : R/u ≤ 1 := (div_le_one hup).mpr (le_trans (le_max_right _ _) hu)
      have htu : t ≤ u^2 := by
        have htu' := le_trans (le_trans (le_max_left t 1) (le_max_left _ R)) hu
        nlinarith [mul_nonneg (show 0 ≤ u-1 by linarith) (show 0 ≤ u by linarith)]
      have hm := bracket_mono ht (sq_pos_of_pos hup) htu
      have hlow := lower_cut hR hup hRu
      have hL : 0 ≤ L u := by
        have hnu := div_nonneg hR hup.le
        have hds : (R/u)^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hRu) (show 0 ≤ 1+R/u by linarith)]
        dsimp [L];exact div_nonneg (mul_nonneg (by linarith) (cut_nonneg hR)) (by positivity)
      change L u ≤ u*w (u^2) at hlow
      change bracket t ≤ 2-(4*u^2*(w (u^2))^2+2*(p0 (u^2))^2) at hm
      nlinarith [sq_nonneg (p0 (u^2)),mul_nonneg (sub_nonneg.mpr hlow) (by linarith : 0 ≤ u*w (u^2)+L u)]
    exact ge_of_tendsto ((tendsto_const_nhds (x:=(2:ℝ))).sub ((hlim.pow 2).const_mul 4)) hle
  have h := ge_of_tendsto ((tendsto_const_nhds (x:=(2:ℝ))).sub (((cut_limit.div_const Real.pi).pow 2).const_mul 4))
    (Filter.eventually_atTop.2 ⟨0, fun R hR => cutBound R hR⟩)
  convert! h using 1
  field_simp [ne_of_gt Real.pi_pos]
  nlinarith [Real.sq_sqrt Real.pi_pos.le]

#print axioms bracket_le_gaussian
end OMA.SkellamEdge

/-! ## SkellamPoisson -/

namespace OMA.SkellamEdge

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Interval Topology

noncomputable abbrev pairLaw (r : ℝ≥0) := (poissonMeasure r).prod (poissonMeasure r)
def diff (a : ℕ × ℕ) : ℤ := (a.1:ℤ) - a.2
noncomputable def freq (j : ℤ) (x : ℝ) (a : ℕ × ℕ) : ℝ := ((diff a-j : ℤ):ℝ)*x
noncomputable def eic (x : ℝ) : ℂ := Complex.exp ((x : ℂ)*Complex.I)

lemma char_single (r : ℝ≥0) (x : ℝ) :
    (∫ k : ℕ, eic (x*(k:ℝ)) ∂poissonMeasure r) = Complex.exp ((r:ℂ)*(eic x-1)) := by
  have h := charFun_map_cast_poissonMeasure r x
  rw [charFun_apply_real,integral_map .of_discrete (by fun_prop)] at h
  simpa [eic] using h

lemma char_pair (r : ℝ≥0) (j : ℤ) (x : ℝ) :
    (∫ a, eic (freq j x a) ∂pairLaw r) = eic (-((j:ℝ)*x)) * ((phi r x : ℝ):ℂ) := by
  have h (a : ℕ × ℕ) : eic (freq j x a) =
      eic (-((j:ℝ)*x)) * (eic (x*(a.1:ℝ)) * eic ((-x)*(a.2:ℝ))) := by
    unfold eic freq diff
    rw [←Complex.exp_add,←Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [h]
  rw [integral_const_mul,pairLaw, integral_prod_mul (fun n : ℕ => eic (x*(n:ℝ))) (fun n : ℕ => eic ((-x)*(n:ℝ))), char_single, char_single,←Complex.exp_add]
  congr 1
  rw [phi,Complex.ofReal_exp]
  congr 1
  simp only [eic,Complex.exp_ofReal_mul_I,Real.cos_neg,Real.sin_neg]
  push_cast
  ring

lemma cos_pair (r : ℝ≥0) (j : ℤ) (x : ℝ) :
    (∫ a, Real.cos (freq j x a) ∂pairLaw r) = Real.cos ((j:ℝ)*x) * phi r x := by
  have hi : Integrable (fun a => eic (freq j x a)) (pairLaw r) := by
    apply Integrable.of_bound (Measurable.of_discrete.aestronglyMeasurable) 1
    filter_upwards with a
    simp [eic]
  have hh := integral_re hi
  change (∫ a, (eic (freq j x a)).re ∂pairLaw r) = (∫ a, eic (freq j x a) ∂pairLaw r).re at hh
  rw [char_pair] at hh
  have hre (y : ℝ) : (eic y).re = Real.cos y := Complex.exp_ofReal_mul_I_re y
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hre, Real.cos_neg] using hh

lemma avg_orthogonal (k : ℤ) :
    (∫ x : ℝ in -Real.pi..Real.pi, Real.cos ((k:ℝ)*x)) =
      if k = 0 then 2*Real.pi else 0 := by
  split_ifs with hk
  · simp [hk];ring
  have hc : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => Real.sin ((k:ℝ)*y))
      (Real.cos ((k:ℝ)*x)*(k:ℝ)) x := (hasDerivAt_const_mul _).sin
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((show Continuous (fun x : ℝ => Real.cos ((k:ℝ)*x)*(k:ℝ)) by fun_prop).intervalIntegrable (μ:=volume) (-Real.pi) Real.pi)
  rw [intervalIntegral.integral_mul_const, mul_neg,Real.sin_neg,Real.sin_int_mul_pi] at hh
  exact (mul_eq_zero.mp (by simpa using hh)).resolve_right hc

theorem fourier_mass (r : ℝ≥0) (j : ℤ) :
    avg (fun x => Real.cos ((j:ℝ)*x)*phi r x) =
      ∫ a, (if diff a = j then 1 else 0 : ℝ) ∂pairLaw r := by
  let f (x : ℝ) (a : ℕ × ℕ) := Real.cos (freq j x a)
  have hf : Integrable (Function.uncurry f) ((volume.restrict (uIoc (-Real.pi) Real.pi)).prod (pairLaw r)) := by
    have : IsFiniteMeasure (volume.restrict (uIoc (-Real.pi) Real.pi)) := by change IsFiniteMeasure (volume.restrict (Ioc _ _)); infer_instance
    have hm : Measurable (fun a : ℕ × ℕ => ((diff a-j:ℤ):ℝ)) := .of_discrete
    have hm' : AEStronglyMeasurable (Function.uncurry f) ((volume.restrict (uIoc (-Real.pi) Real.pi)).prod (pairLaw r)) :=
      (Real.continuous_cos.measurable.comp ((hm.comp measurable_snd).mul measurable_fst)).aestronglyMeasurable
    apply Integrable.of_bound hm' 1
    filter_upwards with a
    exact (Real.norm_eq_abs _).trans_le (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)
  have ha (a : ℕ × ℕ) : (∫ x in -Real.pi..Real.pi, f x a) =
      (2*Real.pi)*(if diff a = j then 1 else 0 : ℝ) := by
    unfold f freq
    rw [avg_orthogonal]
    by_cases h : diff a=j <;> simp [h,sub_eq_zero]
  rw [avg]
  simp_rw [←cos_pair r j]
  change (∫ x in -Real.pi..Real.pi, (∫ a, f x a ∂pairLaw r))/(2*Real.pi) = _
  rw [intervalIntegral_integral_swap hf]
  simp_rw [ha]
  rw [integral_const_mul]
  field_simp [Real.pi_ne_zero]

theorem p0_poisson (r : ℝ≥0) :
    p0 r = ∫ a, (if diff a = 0 then 1 else 0 : ℝ) ∂pairLaw r := by
  simpa [p0] using fourier_mass r 0

theorem p1_poisson (r : ℝ≥0) :
    p1 r = ∫ a, (if diff a = 1 then 1 else 0 : ℝ) ∂pairLaw r := by
  simpa [p1] using fourier_mass r 1

#print axioms p0_poisson
#print axioms p1_poisson
end OMA.SkellamEdge

/-! ## PlanarRotate -/

namespace MultinomialLinearMode.PoissonTail
open MeasureTheory MeasureTheory.Measure Real
open scoped ENNReal

/-- Coordinates diagonalizing the interpolated covariance. -/
noncomputable def diagonalCoords : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (p.1+p.2, p.1-p.2)
  invFun p := ((p.1+p.2)/2, (p.1-p.2)/2)
  left_inv p := by ext <;> dsimp <;> ring
  right_inv p := by ext <;> dsimp <;> ring
  map_add' p q := by ext <;> dsimp <;> ring
  map_smul' s p := by ext <;> dsimp <;> ring

theorem abs_det_diagonalCoords :
    |diagonalCoords.toLinearMap.det|=2 := by
  let f := diagonalCoords.toLinearMap
  have h : f.comp f = (2:ℝ) • LinearMap.id := by
    apply LinearMap.ext
    intro p
    apply Prod.ext <;> simp [f,diagonalCoords, two_smul] <;> ring
  have hd := congrArg LinearMap.det h
  rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id] at hd
  norm_num at hd
  change |f.det|=2
  apply (sq_eq_sq₀ (abs_nonneg _) (by norm_num)).mp
  rw [sq_abs]
  nlinarith

theorem integral_diagonalCoords (f : (ℝ × ℝ) → ℝ) :
    (∫ x : ℝ × ℝ, f (diagonalCoords x)) = (1/2 : ℝ) * ∫ y : ℝ × ℝ, f y := by
  haveI : IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by rw [volume_eq_prod]; infer_instance
  have hd : diagonalCoords.toLinearMap.det ≠ 0 := by
    have h := abs_det_diagonalCoords
    intro e
    rw [e,abs_zero] at h
    norm_num at h
  have hm : MeasurableEmbedding diagonalCoords :=
    diagonalCoords.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  rw [← hm.integral_map]
  change (∫ x, f x ∂Measure.map diagonalCoords.toLinearMap volume) = _
  rw [map_linearMap_addHaar_eq_smul_addHaar volume hd, integral_smul_measure, abs_inv,
    abs_det_diagonalCoords]
  norm_num [smul_eq_mul]

#print axioms integral_diagonalCoords
end MultinomialLinearMode.PoissonTail

/-! ## EllipticRadius -/

namespace MultinomialLinearMode.PoissonTail
open Real Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal

private noncomputable def twoScale (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (a*p.1, b*p.2)
  invFun p := (p.1/a, p.2/b)
  left_inv p := by ext <;> simp [ha,hb]
  right_inv p := by ext <;> dsimp <;> field_simp
  map_add' p q := by ext <;> dsimp <;> ring
  map_smul' s p := by ext <;> dsimp <;> ring

theorem integral_twoScale {a b : ℝ} (ha : 0<a) (hb : 0<b) (F : (ℝ × ℝ) → ℝ) :
    (∫ x : ℝ × ℝ, F (a*x.1, b*x.2)) = (a*b)⁻¹ * ∫ y, F y := by
  let e := twoScale a b ha.ne' hb.ne'
  have hf : e.toLinearMap = (LinearMap.mulLeft ℝ a).prodMap (LinearMap.mulLeft ℝ b) := by
    apply LinearMap.ext
    intro p
    rfl
  have hd : e.toLinearMap.det = a*b := by rw [hf, LinearMap.det_prodMap, LinearMap.det_mulLeft, LinearMap.det_mulLeft]
  have hm : MeasurableEmbedding e := e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have : IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by rw [volume_eq_prod]; infer_instance
  change (∫ x, F (e x)) = _
  rw [← hm.integral_map]
  change (∫ x, F x ∂Measure.map e.toLinearMap volume) = _
  rw [map_linearMap_addHaar_eq_smul_addHaar volume (show e.toLinearMap.det ≠ 0 by
    rw [hd]; exact (mul_pos ha hb).ne'), hd, abs_of_pos (inv_pos.mpr (mul_pos ha hb)),
    integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (mul_pos ha hb).le)]
  rfl

theorem planarRadial (f : ℝ → ℝ) :
    (∫ x : ℝ × ℝ, f (sqrt (x.1^2+x.2^2))) = 2*π*∫ r in Ioi 0, r*f r := by
  rw [← integral_comp_polarCoord_symm, polarCoord_target]
  have h (p : ℝ × ℝ) : sqrt ((polarCoord.symm p).1^2+(polarCoord.symm p).2^2) = |p.1| := by
    change sqrt ((p.1*cos p.2)^2+(p.1*sin p.2)^2) = _
    rw [show (p.1*cos p.2)^2+(p.1*sin p.2)^2=p.1^2 by
      nlinarith [congrArg (fun t : ℝ => p.1^2*t) (sin_sq_add_cos_sq p.2)], sqrt_sq_eq_abs]
  simp_rw [h, smul_eq_mul]
  calc
    _ = ∫ x in Ioi (0:ℝ) ×ˢ Ioo (-π) π, (x.1*f (|x.1|)) * (1:ℝ) := by simp
    _ = (∫ x in Ioi (0:ℝ), x*f |x|) * ∫ _ in Ioo (-π) π, (1:ℝ) := by
      rw [← setIntegral_prod_mul, volume_eq_prod]
    _ = _ := by
      simp only [integral_const, measureReal_restrict_apply MeasurableSet.univ, univ_inter,
        volume_real_Ioo_of_le (a := -π) (b := π) (by linarith [pi_nonneg]), smul_eq_mul, mul_one]
      have h' : (∫ x in Ioi (0:ℝ), x*f |x|) = ∫ x in Ioi (0:ℝ), x*f x := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        simp [abs_of_pos (show 0 < x from hx)]
      rw [h']; ring

theorem ellipticRadiusIntegral {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (f : ℝ → ℝ) :
    (sqrt (4-s^2)/(2*π)) *
        (∫ x : ℝ × ℝ, f (sqrt (2*x.1^2+2*s*x.1*x.2+2*x.2^2))) =
      ∫ r in Ioi (0:ℝ), r*f r := by
  let a := sqrt ((2+s)/2)
  let b := sqrt ((2-s)/2)
  have ha₂ : a^2=(2+s)/2 := sq_sqrt (by positivity)
  have hb₂ : b^2=(2-s)/2 := sq_sqrt (by linarith)
  have ha : 0<a := sqrt_pos.mpr (by positivity)
  have hb : 0<b := sqrt_pos.mpr (by linarith)
  have hdet : sqrt (4-s^2) = 2*a*b := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt (by nlinarith [mul_nonneg (show 0 ≤ 2-s by linarith) (show 0 ≤ 2+s by linarith)])]
    calc
      _ = 4*((2+s)/2)*((2-s)/2) := by ring
      _ = _ := by rw [←ha₂,←hb₂]; ring
  let F := fun x : ℝ × ℝ => f (sqrt (x.1^2+x.2^2))
  let G := fun x : ℝ × ℝ => F (a*x.1,b*x.2)
  have hq (x : ℝ×ℝ) : 2*x.1^2+2*s*x.1*x.2+2*x.2^2 =
      (a*(x.1+x.2))^2+(b*(x.1-x.2))^2 := by
    rw [mul_pow,mul_pow,ha₂,hb₂]; ring
  have hid (x : ℝ×ℝ) : f (sqrt (2*x.1^2+2*s*x.1*x.2+2*x.2^2)) = G (diagonalCoords x) :=
    congrArg (fun y => f (sqrt y)) (hq x)
  simp_rw [hid]
  rw [integral_diagonalCoords]
  change _*((1/2)*∫ x : ℝ×ℝ, F (a*x.1, b*x.2)) = _
  rw [integral_twoScale ha hb]
  dsimp [F]
  rw [planarRadial,hdet]
  field_simp

#print axioms ellipticRadiusIntegral
end MultinomialLinearMode.PoissonTail

/-! ## EllipseError -/

namespace MultinomialLinearMode.PoissonTail
open Real Set MeasureTheory

noncomputable def radius (s : ℝ) (x : ℝ×ℝ) : ℝ :=
  sqrt (2*x.1^2+2*s*x.1*x.2+2*x.2^2)
noncomputable def normalizer (s : ℝ) : ℝ := sqrt (4-s^2)/(2*π)

theorem positiveNormalizer {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) : 0 < normalizer s := by
  unfold normalizer
  apply div_pos _ (by positivity)
  apply sqrt_pos.mpr
  nlinarith [pow_le_one₀ (n:=2) hs hs']

noncomputable def radialKernel (s b : ℝ) (j : ℕ) (x : ℝ×ℝ) :=
  (radius s x)^(2*j) * exp (-b*(radius s x)^2)

theorem ellipseMoment {s b : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hb : 0 < b) (j : ℕ) :
    normalizer s * (∫ x, radialKernel s b j x) = (b⁻¹)^(j+1)*(1/2)*j.factorial := by
  have h := ellipticRadiusIntegral hs hs' (fun r => r^(2*j)*exp (-b*r^2))
  refine h.trans ?_
  rw [← radialGaussianMoment b hb j]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp
  ring

theorem ellipseKernelIntegrable {s b : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hb : 0 < b) (j : ℕ) :
    Integrable (radialKernel s b j) := by
  by_contra hn
  have hh := ellipseMoment hs hs' hb j
  rw [integral_undef hn, mul_zero] at hh
  have hpos : 0 < (b⁻¹)^(j+1)*(1/2)*(j.factorial : ℝ) := by positivity
  linarith

theorem positiveMixtureEnvelope {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (S : Finset ℕ)
    (k : ℕ → ℕ) (b c : ℕ → ℝ) (hb : ∀ i ∈ S, 0 < b i) (F : (ℝ×ℝ) → ℝ)
    (hF : ∀ x, |F x| ≤ ∑ i ∈ S, c i*radialKernel s (b i) (k i) x) :
    |normalizer s*(∫ x, F x)| ≤
      ∑ i ∈ S, c i * (((b i)⁻¹)^(k i+1)*(1/2)*(k i).factorial) := by
  have hI (i) (hi : i ∈ S) : Integrable (fun x => c i*radialKernel s (b i) (k i) x) :=
    (ellipseKernelIntegrable hs hs' (hb i hi) _).const_mul _
  have h := integral_mono_of_nonneg (Filter.Eventually.of_forall (fun x => abs_nonneg (F x)))
    (integrable_finsetSum S hI) (Filter.Eventually.of_forall hF)
  rw [abs_mul,abs_of_pos (positiveNormalizer hs hs')]
  refine (mul_le_mul_of_nonneg_left ((abs_integral_le_integral_abs).trans h) (positiveNormalizer hs hs').le).trans_eq ?_
  rw [integral_finsetSum S hI, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_const_mul, ← ellipseMoment hs hs' (hb i hi) (k i)]
  ring

noncomputable def radialError (r : ℝ) :=
  r^12/31104+7*r^10/5184+31*r^8/1920+7*r^6/120+r^4/24

theorem integratedErrorBound {s t : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 400 ≤ t)
    (F : (ℝ×ℝ) → ℝ) (hF : ∀ x, let r := radius s x
      |F x| ≤ exp (-(11/24)*r^2)*radialError r/t^2 +
        (r^16*exp (-((1/15):ℝ)*r^2)+r^22*exp (-((1/2):ℝ)*r^2))/t^8) :
    |normalizer s*(∫ x, F x)| ≤ 27/t^2 := by
  have ht0 : 0 < t := by linarith
  let S := Finset.range 7
  let k : ℕ → ℕ := fun i => match i with
    | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 6 | 5 => 8 | _ => 11
  let b : ℕ → ℝ := fun i => match i with
    | 5 => 1/15 | 6 => 1/2 | _ => 11/24
  let c : ℕ → ℝ := fun i => match i with
    | 0 => (1/24)/t^2 | 1 => (7/120)/t^2 | 2 => (31/1920)/t^2
    | 3 => (7/5184)/t^2 | 4 => (1/31104)/t^2 | _ => 1/t^8
  have hb (i) (hi : i ∈ S) : 0 < b i := by
    have hm : i<7 := Finset.mem_range.mp hi
    interval_cases i <;> norm_num [b]
  have hp (x) : |F x| ≤ ∑ i ∈ S, c i * radialKernel s (b i) (k i) x := by
    refine (hF x).trans_eq ?_
    norm_num [S,k,b,c,Finset.sum_range_succ,radialKernel,radialError]
    ring
  refine (positiveMixtureEnvelope hs hs' S k b c hb F hp).trans ?_
  norm_num [S,k,b,c,Finset.sum_range_succ,Nat.factorial]
  field_simp
  have hm := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 400) ht 6
  norm_num at hm
  nlinarith

#print axioms integratedErrorBound
end MultinomialLinearMode.PoissonTail

/-! ## GaussianMomentLaw -/

namespace MultinomialLinearMode.PoissonTail
open Real Set MeasureTheory
open scoped Nat

private theorem unnormalizedEvenMoment {b : ℝ} (hb : 0 < b) (j : ℕ) :
    (∫ x : ℝ, x^(2*j)*exp (-b*x^2)) =
      b^(-((j:ℝ)+(1/2:ℝ))) * Gamma ((j:ℝ)+1/2) := by
  have hp := integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=((2*j:ℕ):ℝ)) (b:=b)
    (by norm_num) (lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0) (Nat.cast_nonneg _)) hb
  have hi : (((2*j:ℕ):ℝ)+1)/2 = (j:ℝ)+1/2 := by push_cast; ring
  have hj : -(((2*j:ℕ):ℝ)+1)/2 = -((j:ℝ)+1/2) := by push_cast; ring
  rw [hi, hj] at hp
  simp_rw [Real.rpow_natCast] at hp
  have heven := integral_comp_abs (f:=fun x : ℝ => x^(2*j) * exp (-b*x^2))
  have hpol (x : ℝ) : |x|^(2*j) = x^(2*j) := by rw [pow_mul,pow_mul,sq_abs]
  simp_rw [hpol, sq_abs] at heven
  rw [heven]
  calc
    _ = 2*(b^(-((j:ℝ)+(1/2:ℝ))) * (1/2) * Gamma ((j:ℝ)+1/2)) := by
      congr 1
      simpa using hp
    _ = _ := by ring

noncomputable def normalMoment (a : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ x : ℝ, f x * exp (-(1/(2*a))*x^2))/(∫ x : ℝ, exp (-(1/(2*a))*x^2))

theorem normalMoment_even {a : ℝ} (ha : 0 < a) (j : ℕ) :
    normalMoment a (fun x => x^(2*j)) = ((2*j-1)‼ : ℕ)*a^j := by
  let b : ℝ := 1/(2*a)
  have hb : 0 < b := by dsimp [b]; positivity
  have h0 := unnormalizedEvenMoment hb 0
  simp only [mul_zero, pow_zero, Nat.cast_zero, zero_add, one_mul, Gamma_one_half_eq] at h0
  change (∫ x : ℝ, x^(2*j)*exp (-b*x^2))/(∫ x : ℝ, exp (-b*x^2)) = _
  rw [unnormalizedEvenMoment hb j, h0, Gamma_nat_add_half, neg_add, Real.rpow_add hb,
    Real.rpow_neg hb.le, Real.rpow_natCast]
  have hb0 : b ≠ 0 := hb.ne'
  have hpow : b^(-(1/2:ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
  have hpi : sqrt π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have hid : 2*b*a = 1 := by dsimp [b]; field_simp
  have hx : (2:ℝ)^j*b^j*a^j = 1 := by rw [←mul_pow, ←mul_pow,hid,one_pow]
  field_simp
  nlinarith [hx]

#print axioms normalMoment_even
end MultinomialLinearMode.PoissonTail

/-! ## PlanarCorrection -/

namespace MultinomialLinearMode.PoissonTail
open Real Set MeasureTheory
open scoped Nat BigOperators

private theorem normalMomentPoly {a : ℝ} (ha : 0 < a) (S : Finset ℕ) (p : ℕ → ℕ) (c : ℕ → ℝ) :
    normalMoment a (fun x => ∑ i ∈ S, c i * x^(2*p i)) =
      ∑ i ∈ S, c i * (((2*p i-1)‼ : ℕ)*a^(p i)) := by
  simp_rw [← normalMoment_even ha]
  unfold normalMoment
  simp only [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · simp only [integral_const_mul, div_eq_mul_inv, Finset.sum_mul, mul_assoc]
  · intro i hi
    apply Integrable.const_mul
    have h := integrable_rpow_mul_exp_neg_mul_sq
      (show 0 < 1/(2*a) by positivity)
      (lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0) (Nat.cast_nonneg (2*p i)))
    simp_rw [Real.rpow_natCast] at h
    exact h

private theorem jointMoments {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (S : Finset ℕ)
    (p q : ℕ → ℕ) (c : ℕ → ℝ) :
    normalMoment a (fun z => normalMoment b (fun w =>
      ∑ i ∈ S, (c i * z^(2*p i)) * w^(2*q i))) =
    ∑ i ∈ S, (c i * (((2*q i-1)‼ : ℕ)*b^(q i))) * (((2*p i-1)‼ : ℕ)*a^(p i)) := by
  simp_rw [normalMomentPoly hb]
  calc
    _ = normalMoment a (fun z => ∑ i ∈ S,
        (c i * (((2*q i-1)‼ : ℕ)*b^(q i))) * z^(2*p i)) := by
      congr 1
      funext z
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := normalMomentPoly ha S p _

/-- The actual two independent centered Gaussian integrals appearing after
diagonalizing the quadratic form, evaluated at arbitrary interpolation s. -/
theorem integratedPlanarCorrection {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    normalMoment (2/(2+s)) (fun z => normalMoment (2/(2-s)) (fun w =>
      ((2-s)*(z^4+6*z^2*w^2+w^4)/8+s*z^4)/24 -
        (z-s*z*(z^2-w^2)/8)^2/2)) = correction s := by
  let S := Finset.range 7
  let p : ℕ → ℕ := fun k => match k with
    | 0 => 3 | 1 | 2 => 2 | 3 | 4 | 5 => 1 | _ => 0
  let q : ℕ → ℕ := fun k => match k with
    | 1 | 4 => 1 | 3 | 6 => 2 | _ => 0
  let c : ℕ → ℝ := fun k => match k with
    | 0 | 3 => -s^2/128
    | 1 => s^2/64
    | 2 => 31*s/192+1/96
    | 4 => 1/16-5*s/32
    | 5 => -1/2
    | _ => 1/96-s/192
  have he (z w : ℝ) :
      ((2-s)*(z^4+6*z^2*w^2+w^4)/8+s*z^4)/24 -
        (z-s*z*(z^2-w^2)/8)^2/2 =
      ∑ i ∈ S, (c i * z^(2*p i))*w^(2*q i) := by
    norm_num [S,c,p,q,Finset.sum_range_succ]
    ring
  simp_rw [he]
  rw [jointMoments (show 0 < 2/(2+s) by positivity)
    (show 0 < 2/(2-s) by exact div_pos (by norm_num) (by linarith))]
  rw [← gaussianMomentCorrection_eq hs hs']
  unfold gaussianMomentCorrection
  norm_num [S,c,p,q,Finset.sum_range_succ, Nat.doubleFactorial]
  ring

#print axioms integratedPlanarCorrection
end MultinomialLinearMode.PoissonTail

/-! ## FiveJumpInterior -/

namespace MultinomialLinearMode.PoissonTail
open Real
open scoped BigOperators

private def weight5 (s : ℝ) : Fin 5 → ℝ := ![1-s,1-s,1,1,s]
private def argument5 (u v : ℝ) : Fin 5 → ℝ := ![u,v,-u,-v,u+v]

noncomputable def realPhase (s h u v : ℝ) :=
  h^2*((2-s)*(cos (u/h)-1+(cos (v/h)-1))+s*(cos ((u+v)/h)-1))
noncomputable def imagPhase (s h u v : ℝ) :=
  (u+v)/h + h^2*s*(sin ((u+v)/h)-sin (u/h)-sin (v/h))
def quarticJump (s u v : ℝ) := (2-s)*(u^4+v^4)+s*(u+v)^4
def cubicJump (s u v : ℝ) := 3*s*u*v*(u+v)
noncomputable def firstPoly (s u v : ℝ) :=
  quarticJump s u v /24 - (u+v-cubicJump s u v/6)^2/2
noncomputable def poissonIntegrand (s h : ℝ) (x : ℝ×ℝ) :=
  exp (realPhase s h x.1 x.2)*cos (imagPhase s h x.1 x.2)
noncomputable def gaussComparison (s h : ℝ) (x : ℝ×ℝ) :=
  exp (-(radius s x)^2/2)*(1+firstPoly s x.1 x.2/h^2)

private theorem radiusSq {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (u v : ℝ) :
    (radius s (u,v))^2 = jumpNormSq s u v :=
  sq_sqrt ((sq_nonneg _).trans (jumpFormsSquared hs hs' u v).1)

theorem innerFiveJump {s h : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hh : 0 < h)
    (x : ℝ×ℝ) (hin : radius s x ≤ h) :
    |poissonIntegrand s h x - gaussComparison s h x| ≤
      exp (-(11/24)*(radius s x)^2)*radialError (radius s x)/h^4 := by
  obtain ⟨u,v⟩ := x
  let r := radius s (u,v)
  have hr : 0 ≤ r := sqrt_nonneg _
  have hsq : r^2 = jumpNormSq s u v := radiusSq hs hs' u v
  have hu : |u| ≤ r := by
    apply (sq_le_sq₀ (abs_nonneg _) hr).mp
    rw [sq_abs,hsq]
    exact (jumpFormsSquared hs hs' u v).1
  have hv : |v| ≤ r := by
    apply (sq_le_sq₀ (abs_nonneg _) hr).mp
    rw [sq_abs,hsq]
    exact (jumpFormsSquared hs hs' u v).2.1
  have hz : |u+v| ≤ r := by
    apply (sq_le_sq₀ (abs_nonneg _) hr).mp
    rw [sq_abs,hsq]
    exact (jumpFormsSquared hs hs' u v).2.2
  have hw (i : Fin 5) (_hi : i ∈ Finset.univ) : 0 ≤ weight5 s i := by fin_cases i <;> simp [weight5] <;> linarith
  have hl (i : Fin 5) (_hi : i ∈ Finset.univ) : |argument5 u v i| ≤ r := by
    fin_cases i <;> simp [argument5, hu,hv,hz]
  have hsum : ∑ i ∈ Finset.univ, weight5 s i*(argument5 u v i)^2 = r^2 := by
    simp [weight5,argument5,Fin.sum_univ_succ,hsq,jumpNormSq]
    ring
  let A := average (Finset.univ : Finset (Fin 5)) (fun i => h^2*weight5 s i) (fun i => argument5 u v i/h)
  have hδ : A (fun y => cos y - 1 + y^2/2) = realPhase s h u v + r^2/2 := by
    simp [A,average,weight5,argument5,Fin.sum_univ_succ,neg_div,cos_neg,realPhase,hsq,jumpNormSq]
    field_simp
    ring
  have hψ : (u+v)/h + A (fun y => sin y-y) = imagPhase s h u v := by
    simp [A,average,weight5,argument5,Fin.sum_univ_succ,neg_div,sin_neg,imagPhase]
    field_simp
    ring
  have ha : A (fun y => y^4/24) = quarticJump s u v/(24*h^2) := by
    simp [A,average,weight5,argument5,Fin.sum_univ_succ,quarticJump]
    field_simp
    ring
  have hb : (u+v)/h - A (fun y => y^3/6) = (u+v-cubicJump s u v/6)/h := by
    simp [A,average,weight5,argument5,Fin.sum_univ_succ,cubicJump]
    field_simp
    ring
  have hraw := innerWalkExpansion Finset.univ (weight5 s) (argument5 u v) hh hr hin hz hw hl hsum
  change |exp (A (fun y => cos y-1+y^2/2))*cos ((u+v)/h+A (fun y => sin y-y)) -
    (1 + A (fun y => y^4/24) - ((u+v)/h-A (fun y => y^3/6))^2/2)| ≤ _ at hraw
  rw [hδ,hψ,ha,hb] at hraw
  let g := exp (-r^2/2)
  have hmul := mul_le_mul_of_nonneg_left hraw (show 0 ≤ g from (exp_pos _).le)
  have hx : ∀ t, g*exp (t+r^2/2) = exp t := by
    intro t
    dsimp [g]; rw [←exp_add]; congr 1; ring
  have hy : g*exp (r^2/24) = exp (-(11/24)*r^2) := by
    dsimp [g]; rw [←exp_add]; congr 1; ring
  calc
    _ = g * |exp (realPhase s h u v+r^2/2)*cos (imagPhase s h u v) -
        (1+quarticJump s u v/(24*h^2)-((u+v-cubicJump s u v/6)/h)^2/2)| := by
      have hg : |g| = g := abs_of_pos (exp_pos _)
      conv_rhs => rw [←hg, ←abs_mul, mul_sub, ←mul_assoc, hx]
      unfold poissonIntegrand gaussComparison firstPoly
      dsimp only
      congr 1
      change _ = exp (realPhase s h u v) * cos (imagPhase s h u v) - g*_
      dsimp [g,r]
      field_simp
      ring
    _ ≤ _ := hmul
    _ = _ := by
      change g*(exp (r^2/24)/h^4*_) = exp (_)*radialError r/h^4
      unfold radialError
      have hp := radialPolynomial r
      rw [hp, ←hy]
      ring

#print axioms innerFiveJump
end MultinomialLinearMode.PoissonTail

/-! ## LatticeInversion -/

open MeasureTheory Real Set
namespace BanicFourier
noncomputable section
def latticeChar1 (j : ℤ) (x : ℝ) : ℂ := Complex.exp ((j:ℂ)*Complex.I*x)
def latticeChar (j : ℤ × ℤ) (x : ℝ × ℝ) : ℂ := latticeChar1 j.1 x.1 * latticeChar1 j.2 x.2
def square : Set (ℝ × ℝ) := Icc (-Real.pi) Real.pi ×ˢ Icc (-Real.pi) Real.pi

@[simp] theorem norm_latticeChar1 (j : ℤ) (x : ℝ) : ‖latticeChar1 j x‖=1 := by
  simp [latticeChar1, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
@[simp] theorem norm_latticeChar (j : ℤ × ℤ) (x : ℝ × ℝ) : ‖latticeChar j x‖=1 := by
  simp [latticeChar]

theorem integral_latticeChar1 (j : ℤ) :
    ∫ x in Icc (-Real.pi) Real.pi, latticeChar1 j x =
      if j=0 then (2*Real.pi:ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  by_cases h : j=0
  · subst j
    simp [latticeChar1, intervalIntegral.integral_const]
    ring
  · rw [if_neg h]
    unfold latticeChar1
    rw [integral_exp_mul_complex (by exact mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero)]
    have he : ((j:ℂ)*Complex.I)*(Real.pi:ℝ) =
        (j:ℂ)*(2*(Real.pi:ℂ)*Complex.I) + ((j:ℂ)*Complex.I)*((-Real.pi:ℝ):ℂ) := by push_cast; ring
    rw [he,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I]; simp

theorem integral_latticeChar (j : ℤ × ℤ) :
    ∫ x in square, latticeChar j x =
      if j=0 then ((2*Real.pi:ℂ)^2) else 0 := by
  rw [square,Measure.volume_eq_prod]
  unfold latticeChar
  rw [setIntegral_prod_mul, integral_latticeChar1, integral_latticeChar1]
  cases j with
  | mk a b =>
    by_cases h : a=0 <;> by_cases g : b=0 <;> simp [h,g,Prod.ext_iff,pow_two]

theorem latticeChar_sub (z a : ℤ × ℤ) (p : ℝ × ℝ) :
    latticeChar (-a) p * latticeChar z p = latticeChar (z-a) p := by
  unfold latticeChar latticeChar1
  rcases z with ⟨z₁,z₂⟩
  rcases a with ⟨a₁,a₂⟩
  simp only [Prod.fst_neg,Prod.snd_neg,Prod.fst_sub,Prod.snd_sub,Int.cast_neg,Int.cast_sub]
  repeat rw [← Complex.exp_add]
  congr 1
  ring

def latticeTransform (μ : Measure (ℤ × ℤ)) (p : ℝ × ℝ) : ℂ :=
  ∫ z, latticeChar z p ∂μ

theorem lattice_fourier_inversion (μ : Measure (ℤ × ℤ)) [IsFiniteMeasure μ] (a : ℤ × ℤ) :
    ∫ p in square, latticeChar (-a) p*latticeTransform μ p =
      ((μ {a}).toReal : ℂ)*(2*Real.pi)^2 := by
  let ν := (volume : Measure (ℝ × ℝ)).restrict square
  have hB : IsCompact square := isCompact_Icc.prod isCompact_Icc
  let : IsFiniteMeasure ν := ⟨by
    dsimp [ν]; rw [Measure.restrict_apply_univ]; exact hB.measure_lt_top⟩
  let F := fun (p : ℝ × ℝ) (z : ℤ × ℤ) => latticeChar (z-a) p
  have hco : Continuous (Function.uncurry F) := by
    have hz (i : ℤ × ℤ → ℂ) : Continuous (fun p : (ℝ×ℝ) × (ℤ×ℤ) => i p.2) :=
      (continuous_of_discreteTopology (f:=i)).comp continuous_snd
    dsimp [Function.uncurry,F,latticeChar,latticeChar1]
    fun_prop (disch := exact hz _)
  have hi : Integrable (Function.uncurry F) (ν.prod μ) := by
    apply (integrable_const (1:ℝ)).mono' hco.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun _ => (norm_latticeChar ..).le)
  calc
    _ = ∫ p, ∫ z, F p z ∂μ ∂ν := by
      apply integral_congr_ae
      filter_upwards with p
      unfold latticeTransform
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z => latticeChar_sub z a p)
    _ = ∫ z, ∫ p, F p z ∂ν ∂μ := integral_integral_swap hi
    _ = ∫ z, ({a}:Set (ℤ × ℤ)).indicator (fun _ => (2*(Real.pi:ℂ))^2) z ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      dsimp only [F,ν]
      rw [integral_latticeChar]
      by_cases h : z=a <;> simp [h,Set.indicator,sub_eq_zero]
    _ = _ := by
      rw [integral_indicator (measurableSet_singleton a),setIntegral_const]
      simp [Measure.real,Complex.real_smul]
#print axioms lattice_fourier_inversion
end
end BanicFourier

/-! ## LatticeWalk -/

namespace BanicFourier
open MeasureTheory Set OMA.MultinomialSharedSteps
open scoped BigOperators
noncomputable section
def walkSymbol {ι : Type*} [Fintype ι] (w : ι → ℝ) (δ : ι → ℤ × ℤ) (p : ℝ × ℝ) : ℂ :=
  ∑ i, (w i : ℂ)*latticeChar (δ i) p

theorem continuous_latticeChar (j : ℤ × ℤ) : Continuous (latticeChar j) := by
  unfold latticeChar latticeChar1; fun_prop

theorem continuous_walkSymbol {ι : Type*} [Fintype ι] (w : ι → ℝ) (δ : ι → ℤ × ℤ) :
    Continuous (walkSymbol w δ) := by
  unfold walkSymbol
  exact continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_latticeChar _))

theorem latticeChar_add (x y : ℤ × ℤ) (p : ℝ × ℝ) :
    latticeChar x p * latticeChar y p = latticeChar (x+y) p := by
  simpa [sub_neg_eq_add, add_comm] using latticeChar_sub y (-x) p

theorem walk_integral_law {ι : Type*} [Fintype ι] (a b : ι → ℝ) (δ : ι → ℤ × ℤ)
    (s : ℝ) (j x : ℤ × ℤ) (m : ℕ) :
    ∫ p in square, latticeChar (x-j) p * (walkSymbol (fun i => a i+s*b i) δ p)^m =
      (2*Real.pi:ℂ)^2*(walk a b δ (fun v => if v=j then 1 else 0) s m x : ℝ) := by
  classical
  let w := fun i => a i+s*b i
  let ψ := walkSymbol w δ
  let K : ℂ := (2*Real.pi:ℂ)^2
  have hB : IsCompact square := isCompact_Icc.prod isCompact_Icc
  induction m generalizing x with
  | zero =>
    simp only [pow_zero,mul_one,walk]
    rw [integral_latticeChar]
    by_cases h : x=j <;> simp [h,sub_eq_zero]
  | succ m ih =>
    have point (p : ℝ×ℝ) :
        latticeChar (x-j) p*(ψ p)^(m+1) =
        ∑ i, (w i:ℂ)*(latticeChar (x+δ i-j) p*(ψ p)^m) := by
      rw [pow_succ]
      change _*(_*(∑ i, (w i:ℂ)*latticeChar (δ i) p)) = _
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hh : x+δ i-j = (x-j)+δ i := by abel
      rw [hh,← latticeChar_add]; ring
    change (∫ p in square, latticeChar (x-j) p*(ψ p)^(m+1)) = _
    simp_rw [point]
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul]
      change (∑ i, (w i:ℂ)*(∫ p in square, latticeChar (x+δ i-j) p*(walkSymbol _ δ p)^m)) = _
      simp only [walk,step,Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [ih (x+δ i)]
      dsimp [w]; ring
    · intro i _
      have h : Continuous (fun p => (w i:ℂ)*(latticeChar (x+δ i-j) p*(ψ p)^m)) :=
        continuous_const.mul ((continuous_latticeChar _).mul ((continuous_walkSymbol _ _).pow m))
      exact h.continuousOn.integrableOn_compact hB

theorem interpolated_symbol (p s u v : ℝ) :
    walkSymbol (fun i => disjoint p i+s*slope p i) jump (u,v) =
      1+(p:ℂ)*fiveJumpSymbol s u v := by
  change (∑ i : Fin 6, (((disjoint p i+s*slope p i):ℝ):ℂ)*latticeChar (jump i) (u,v)) =
    1+(p:ℂ)*∑ i : Fin 5, ((![1-s,1-s,1,1,s] i : ℝ):ℂ)*
      (Complex.exp (((![u,v,-u,-v,u+v] i : ℝ):ℂ)*Complex.I)-1)
  simp [Fin.sum_univ_succ, disjoint,OMA.MultinomialSharedSteps.slope,jump,latticeChar,latticeChar1,
    add_mul,Complex.exp_add,mul_comm Complex.I,Complex.exp_neg]
  ring
#print axioms walk_integral_law
#print axioms interpolated_symbol
end
end BanicFourier

/-! ## PoissonFourierLaw -/

namespace BanicFourier
open MeasureTheory ProbabilityTheory Set OMA.MultinomialSharedSteps OMA.PoissonEdgeMix
open scoped NNReal BigOperators
noncomputable section

theorem poisson_complex_hasSum (r : ℝ≥0) (z : ℂ) :
    HasSum (fun m : ℕ => (μ r m : ℂ)*z^m) (Complex.exp ((r:ℂ)*(z-1))) := by
  have h : HasSum (fun m : ℕ => ((r:ℂ)*z)^m/(m.factorial:ℂ)) (Complex.exp ((r:ℂ)*z)) := by
    rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp _
  have h' := h.mul_left (Complex.exp (-(r:ℂ)))
  rw [←Complex.exp_add,show -(r:ℂ)+(r:ℂ)*z=(r:ℂ)*(z-1) by ring] at h'
  have he (m : ℕ) : (μ r m:ℂ)*z^m = Complex.exp (-(r:ℂ))*(((r:ℂ)*z)^m/(m.factorial:ℂ)) := by
    rw [μ, poissonMeasure_real_singleton]
    push_cast
    rw [mul_pow]
    ring
  simpa only [he] using h'

theorem norm_walkSymbol_le_one {s : ℝ} (hs : s ∈ Icc 0 1) (p : ℝ × ℝ) :
    ‖walkSymbol (wt s) jump p‖ ≤ 1 := by
  unfold walkSymbol
  calc
    _ ≤ ∑ i : Fin 6, ‖(wt s i:ℂ)*latticeChar (jump i) p‖ := norm_sum_le _ _
    _ = 1 := by
      simpa only [norm_mul,norm_latticeChar,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (wt_nonneg hs _)] using wt_mass s

def atom (j v : ℤ × ℤ) : ℝ := if v=j then 1 else 0

def poissonWalkAtom (r : ℝ≥0) (s : ℝ) (j : ℤ×ℤ) : ℝ :=
  ∑' m, μ r m * avg s m (atom j)

theorem poisson_atom_summable (r : ℝ≥0) {s : ℝ} (hs : s ∈ Icc 0 1) (j : ℤ × ℤ) :
    Summable (fun m => μ r m * avg s m (atom j)) := by
  have ha (m : ℕ) : 0 ≤ avg s m (atom j) ∧ avg s m (atom j) ≤ 1 :=
    walk_unit_range hs m _ (by intro v; unfold atom; split <;> norm_num) _
  apply Summable.of_nonneg_of_le _ _ (mass_hasSum r).summable
  · intro m; exact mul_nonneg (mass_zero_le r m) (ha m).1
  · intro m; exact mul_le_of_le_one_right (mass_zero_le r m) (ha m).2

theorem poisson_walk_inversion_atom (r : ℝ≥0) {s : ℝ} (hs : s ∈ Icc 0 1) (j : ℤ×ℤ) :
    ∫ p in square, latticeChar (-j) p *
        Complex.exp (((r:ℂ)/4)*fiveJumpSymbol s p.1 p.2) =
      (2*Real.pi:ℂ)^2 * (poissonWalkAtom r s j : ℂ) := by
  let ν := (volume : Measure (ℝ × ℝ)).restrict square
  have hB : IsCompact square := isCompact_Icc.prod isCompact_Icc
  let : IsFiniteMeasure ν := ⟨by
    dsimp [ν]; rw [Measure.restrict_apply_univ]; exact hB.measure_lt_top⟩
  let χ := latticeChar (-j)
  let ψ := walkSymbol (wt s) jump
  let F := fun (m : ℕ) (p : ℝ×ℝ) => (μ r m:ℂ)*(χ p*(ψ p)^m)
  let f := fun (p : ℝ×ℝ) => χ p*Complex.exp ((r:ℂ)*(ψ p-1))
  have bound (m : ℕ) (p : ℝ×ℝ) : ‖F m p‖ ≤ μ r m := by
    simp only [F,χ,norm_mul, Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg (mass_zero_le r m),
      norm_latticeChar,one_mul,norm_pow]
    exact mul_le_of_le_one_right (mass_zero_le r m)
      (pow_le_one₀ (norm_nonneg _) (norm_walkSymbol_le_one hs p))
  have h := hasSum_integral_of_dominated_convergence
    (μ:=ν) (F:=F) (f:=f) (fun m _ => μ r m)
    (fun m => (continuous_const.mul ((continuous_latticeChar _).mul
      ((continuous_walkSymbol _ _).pow m))).aestronglyMeasurable)
    (fun m => ae_of_all _ (bound m))
    (ae_of_all _ (fun _ => (mass_hasSum r).summable))
    (by simpa only [(mass_hasSum r).tsum_eq] using (integrable_const (μ:=ν) (1:ℝ)))
    (ae_of_all _ (fun p => by simpa only [F,f,mul_left_comm] using
      (poisson_complex_hasSum r (ψ p)).mul_left (χ p)))
  have hi (m : ℕ) : (∫ p, F m p ∂ν) =
      (2*Real.pi:ℂ)^2*(((μ r m*avg s m (atom j)):ℝ):ℂ) := by
    change (∫ p in square, (μ r m:ℂ)*(χ p*(ψ p)^m)) = _
    rw [integral_const_mul]
    have hwalk := walk_integral_law (disjoint (1/4)) (OMA.MultinomialSharedSteps.slope (1/4))
      jump s j 0 m
    rw [zero_sub] at hwalk
    change (μ r m:ℂ)*(∫ p in square, latticeChar (-j) p *
          (walkSymbol (fun i => disjoint (1/4) i + s*OMA.MultinomialSharedSteps.slope (1/4) i) jump p)^m) = _
    rw [hwalk]
    push_cast
    unfold avg atom
    rw [show (0:ℤ×ℤ) = (0,0) from rfl]
    ring
  simp_rw [hi] at h
  have hpo : HasSum (fun m : ℕ => (((μ r m*avg s m (atom j)):ℝ):ℂ)) (poissonWalkAtom r s j:ℂ) :=
    Complex.hasSum_ofReal.mpr (poisson_atom_summable r hs j).hasSum
  have hh := h.unique (hpo.mul_left ((2*Real.pi:ℂ)^2))
  convert hh using 2
  funext p
  dsimp [f,ψ,χ,wt]
  rw [show walkSymbol (wt s) jump p = 1+((1/4:ℝ):ℂ)*fiveJumpSymbol s p.1 p.2 from interpolated_symbol _ _ _ _]
  push_cast
  congr 2 <;> ring

theorem poisson_walk_inversion (r : ℝ≥0) {s : ℝ} (hs : s ∈ Icc 0 1) (j : ℤ) :
    ∫ p in square, latticeChar (-(j,j)) p *
        Complex.exp (((r:ℂ)/4)*fiveJumpSymbol s p.1 p.2) =
      (2*Real.pi:ℂ)^2 * (poissonHit r s j : ℂ) := by
  have he : atom (j,j) = hit j := by funext v; simp [atom, hit,Prod.ext_iff]
  simpa only [poissonWalkAtom,poissonHit,he] using poisson_walk_inversion_atom r hs (j,j)

#print axioms poisson_walk_inversion_atom
#print axioms poisson_walk_inversion
end
end BanicFourier

/-! ## LocalMassTransfer -/

namespace BanicFourier
open MeasureTheory ProbabilityTheory Set OMA.MultinomialSharedSteps OMA.PoissonEdgeMix
open scoped NNReal BigOperators
noncomputable section

theorem continuous_fiveJumpSymbol (s : ℝ) :
    Continuous (fun p : ℝ×ℝ => fiveJumpSymbol s p.1 p.2) := by
  have h := (continuous_walkSymbol
    (fun i => disjoint 1 i + s * OMA.MultinomialSharedSteps.slope 1 i) jump).sub
    (continuous_const (y := (1:ℂ)))
  convert h using 1
  funext p
  have hh := interpolated_symbol 1 s p.1 p.2
  simp at hh
  change _ = walkSymbol _ _ p - 1
  rw [show walkSymbol (fun i => disjoint 1 i + s * OMA.MultinomialSharedSteps.slope 1 i) jump p =
      1+fiveJumpSymbol s p.1 p.2 from hh]
  ring

theorem finite_walk_inversion (n : ℕ) (m : ℕ) (s : ℝ) (j : ℤ) :
    ∫ p in square, latticeChar (-(j,j)) p *
        (1+fiveJumpSymbol s p.1 p.2 / (n:ℂ))^m =
      (2*Real.pi:ℂ)^2 * (walk (disjoint (1/(n:ℝ)))
        (OMA.MultinomialSharedSteps.slope (1/(n:ℝ))) jump (hit j) s m (0,0) : ℝ) := by
  have h := walk_integral_law (disjoint (1/(n:ℝ)))
    (OMA.MultinomialSharedSteps.slope (1/(n:ℝ))) jump s (j,j) 0 m
  have hk : (fun v : ℤ × ℤ => if v=(j,j) then (1:ℝ) else 0) = hit j := by
    funext v; simp [hit,Prod.ext_iff]
  rw [hk,zero_sub,show (0:ℤ×ℤ)=(0,0) from rfl] at h
  convert h using 2
  funext p
  have hh := interpolated_symbol (1/(n:ℝ)) s p.1 p.2
  change _ = _ * (walkSymbol _ _ (p.1,p.2))^m
  rw [hh]
  push_cast
  rw [div_eq_inv_mul,one_div]

def localErrorConstant : ℝ :=
  let a : ℝ := 1/(4*Real.pi^2)
  ((162/a^2+36/a)*Real.pi/a)/(2*Real.pi)^2

def poissonizedIntensity (N n : ℕ) : ℝ≥0 :=
  4*((N:ℝ≥0)/n)

/-- A single estimate for the finite and compound-Poisson local masses, uniform in the
interpolating correlation s, the two deleted draws k, and the diagonal lattice target j. -/
theorem actual_local_mass_compare {N n k : ℕ} (hN : 6 ≤ N) (hn : 16 ≤ n)
    (hk : k ≤ 2) {s : ℝ} (hs : s ∈ Icc 0 1) (j : ℤ) :
    |walk (disjoint (1/(n:ℝ))) (OMA.MultinomialSharedSteps.slope (1/(n:ℝ)))
      jump (hit j) s (N-k) (0,0) - poissonHit (poissonizedIntensity N n) s j| ≤
      localErrorConstant / ((N:ℝ)*((N:ℝ)/n)) := by
  let χ := latticeChar (-(j,j))
  let z := fun p : ℝ×ℝ => fiveJumpSymbol s p.1 p.2 / (n:ℂ)
  let F := fun p : ℝ×ℝ => χ p*((1+z p)^(N-k))
  let G := fun p : ℝ×ℝ => χ p*Complex.exp ((N:ℂ)*z p)
  let K := (2*Real.pi:ℂ)^2
  let P := walk (disjoint (1/(n:ℝ))) (OMA.MultinomialSharedSteps.slope (1/(n:ℝ))) jump (hit j) s (N-k) (0,0)
  let Q := poissonHit (poissonizedIntensity N n) s j
  let a : ℝ := 1/(4*Real.pi^2)
  have hF : (∫ p in square, F p) = K*(P:ℂ) := finite_walk_inversion n (N-k) s j
  have hG : (∫ p in square, G p) = K*(Q:ℂ) := by
    convert poisson_walk_inversion (poissonizedIntensity N n) hs j using 2
    funext p
    change χ p * Complex.exp ((N:ℂ)*z p) = χ p * Complex.exp _
    dsimp [z,poissonizedIntensity]
    push_cast
    congr 2 <;> ring
  have hB : IsCompact square := isCompact_Icc.prod isCompact_Icc
  have cz : Continuous z := (continuous_fiveJumpSymbol s).div_const _
  have cF : Continuous F := (continuous_latticeChar _).mul ((continuous_const.add cz).pow _)
  have cG : Continuous G := (continuous_latticeChar _).mul
    (Complex.continuous_exp.comp (continuous_const.mul cz))
  have h := fiveJump_integrated_compare hN hn hk s hs.1 hs.2 χ (fun p => (norm_latticeChar _ p).le)
  change ‖∫ p in square, χ p * ((1+z p)^(N-k)-Complex.exp ((N:ℂ)*z p))‖ ≤
    ((162/a^2+36/a)*Real.pi/a)/((N:ℝ)*((N:ℝ)/n)) at h
  have hd (p : ℝ×ℝ) : χ p*((1+z p)^(N-k)-Complex.exp ((N:ℂ)*z p)) = F p-G p := mul_sub _ _ _
  simp_rw [hd] at h
  rw [integral_sub (cF.continuousOn.integrableOn_compact hB)
      (cG.continuousOn.integrableOn_compact hB),hF,hG,←mul_sub, norm_mul,
      show (P:ℂ)-(Q:ℂ) = ((P-Q:ℝ):ℂ) from (Complex.ofReal_sub _ _).symm,
      Complex.norm_real,Real.norm_eq_abs] at h
  have hkpos : 0 < (2*Real.pi)^2 := sq_pos_of_pos (by positivity)
  have nk : ‖K‖ = (2*Real.pi)^2 := by
    dsimp [K]; rw [norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    norm_num
  rw [nk] at h
  change |P-Q| ≤ _
  dsimp [localErrorConstant]
  subst a
  rw [div_div, mul_comm ((2*Real.pi)^2), ← div_div]
  exact (le_div_iff₀ hkpos).2 (by simpa [mul_comm] using h)
#print axioms actual_local_mass_compare
end
end BanicFourier

/-! ## OccupancyProfileBound -/

namespace OMA.OccupancyProfileBound

open ProbabilityTheory MeasureTheory
open scoped NNReal

/-- Splits the variance against the real Poisson law at a cutoff. Inputs
are certified upper bounds for the mass and absolute centered deviation on
the retained counts, and a certified upper bound for the omitted tail. -/
theorem poisson_variance_cell (t : ℝ≥0) (g : ℕ → ℝ) (c : ℝ)
    (P D : ℕ → ℝ) (K : ℕ) (tail : ℝ)
    (hmass : ∀ n ∈ Finset.range K, (poissonMeasure t).real {n} ≤ P n)
    (hdev : ∀ n ∈ Finset.range K, |g n - c| ≤ D n)
    (hsum : Summable (fun n : ℕ => (poissonMeasure t).real {n} * (g n-c)^2))
    (htail : ∑' j : ℕ, (poissonMeasure t).real {j+K} * (g (j+K)-c)^2 ≤ tail) :
    variance g (poissonMeasure t) ≤ (∑ n ∈ Finset.range K, P n * (D n)^2) + tail := by
  have v := variance_le_expectation_sq (μ := poissonMeasure t)
    (X := fun n => g n - c) (Measurable.aestronglyMeasurable .of_discrete)
  rw [variance_sub_const (Measurable.aestronglyMeasurable .of_discrete)] at v
  rw [integral_poissonMeasure] at v
  simp only [Pi.pow_apply, smul_eq_mul, ← poissonMeasure_real_singleton] at v
  rw [← hsum.sum_add_tsum_nat_add K] at v
  refine v.trans (add_le_add (Finset.sum_le_sum fun n hn => ?_) htail)
  apply mul_le_mul (hmass n hn) _ (sq_nonneg _) ((measureReal_nonneg).trans (hmass n hn))
  nlinarith [sq_abs (g n-c),
    mul_nonneg (sub_nonneg.mpr (hdev n hn)) (add_nonneg ((abs_nonneg _).trans (hdev n hn)) (abs_nonneg (g n-c)))]

/-- Rounding-safe scalar normalization at positive endpoints. -/
theorem profile_upper {l r t m m₀ a a₀ V W : ℝ} (hl : 0 < l) (hl' : l ≤ t)
    (hr : t ≤ r) (hm : 0 ≤ m₀) (hm' : m₀ ≤ m) (ha : 0 ≤ a₀) (ha' : a₀ ≤ a)
    (hV : 0 ≤ V) (hW : V ≤ W) :
    2-m^2/t-4*a^2+2*V/t ≤ 2-m₀^2/r-4*a₀^2+2*W/l := by
  have ht := hl.trans_le hl'
  have hr0 := ht.trans_le hr
  have h1 : m₀^2/r ≤ m^2/t :=
    (div_le_div_of_nonneg_left (sq_nonneg _) ht hr).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hm hm' 2) ht.le)
  have h2 : V/t ≤ W/l :=
    (div_le_div_of_nonneg_left hV hl hl').trans (div_le_div_of_nonneg_right hW hl.le)
  have h3 := pow_le_pow_left₀ ha ha' 2
  simp only [mul_div_assoc] at *
  linarith

#print axioms poisson_variance_cell
#print axioms profile_upper

end OMA.OccupancyProfileBound

/-! ## CertificateMoments -/

namespace MultinomialLocalization.IntervalArithmetic

def sumBounds (b : ℕ → Bounds) (n : ℕ) : Bounds :=
  ⟨∑ k ∈ Finset.range n, (b k).lo, ∑ k ∈ Finset.range n, (b k).hi⟩

theorem sumBounds_sound {b : ℕ → Bounds} {u : ℤ} {f : ℕ → ℝ}
    (n : ℕ) (h : ∀ k, encloses (b k) u (f k)) :
    encloses (sumBounds b n) u (∑ k ∈ Finset.range n, f k) := by
  unfold encloses sumBounds
  dsimp only
  push_cast
  rw [Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun k _ => (h k).1, Finset.sum_le_sum fun k _ => (h k).2⟩

/-- Interval evaluation of g(k,t)=(k-t)(2CDF(k)-1)+2t p(k), with t=z/q. -/
def gBounds (k z q : ℕ) (u : ℤ) (cdf mass : Bounds) : Bounds :=
  let w : ℤ := (k : ℤ)*q-z
  let v := w*(2*cdf.lo-u)
  let v' := w*(2*cdf.hi-u)
  ⟨(min v v'+2*z*mass.lo)/q, roundUp (max v v'+2*z*mass.hi) q⟩

theorem gBounds_sound {k z q : ℕ} {u : ℤ} {cdf mass : Bounds} {F p : ℝ}
    (hq : 0 < q) (hF : encloses cdf u F) (hp : encloses mass u p) :
    encloses (gBounds k z q u cdf mass) u
      (((k:ℝ)-z/q)*(2*F-1) + 2*(z:ℝ)/q*p) := by
  let w : ℤ := (k:ℤ)*q-z
  let a : ℤ := w*(2*cdf.lo-u)
  let b : ℤ := w*(2*cdf.hi-u)
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hqz : (0:ℤ) < q := by exact_mod_cast hq
  have hz : (0:ℝ) ≤ 2*z := by positivity
  obtain ⟨fl,fu⟩ := hF
  obtain ⟨pl,pu⟩ := hp
  have hl : (2*cdf.lo-u : ℤ) ≤ (2*u*F-u : ℝ) := by push_cast; linarith
  have hr : (2*u*F-u : ℝ) ≤ (2*cdf.hi-u : ℤ) := by push_cast; linarith
  push_cast at hl hr
  have hh : (min a b:ℤ) ≤ (w:ℝ)*(2*u*F-u) ∧
      (w:ℝ)*(2*u*F-u) ≤ (max a b:ℤ) := by
    dsimp [a,b]
    push_cast
    rcases le_or_gt (0:ℝ) w with h | h
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hl h),
        (mul_le_mul_of_nonneg_left hr h).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hr h.le),
        (mul_le_mul_of_nonpos_left hl h.le).trans (le_max_left _ _)⟩
  have zlo := mul_le_mul_of_nonneg_left pl hz
  have zhi := mul_le_mul_of_nonneg_left pu hz
  have hval : (u:ℝ)*(((k:ℝ)-z/q)*(2*F-1) + 2*(z:ℝ)/q*p) =
      ((w:ℝ)*(2*u*F-u)+2*(z:ℝ)*(u*p))/q := by
    dsimp [w]
    push_cast
    field_simp
    <;> ring
  change ((_ / (q:ℤ) : ℤ) : ℝ) ≤ _ ∧ _ ≤ ((roundUp _ (q:ℤ)):ℝ)
  rw [hval]
  refine ⟨(le_div_iff₀ hq').2 ?_, (div_le_iff₀ hq').2 ?_⟩
  · have h := floor_product (min a b+2*z*mass.lo) hqz
    push_cast only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] at h
    exact h.trans (add_le_add hh.1 zlo)
  · have h := ceil_product (max a b+2*z*mass.hi) hqz
    push_cast only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] at h
    exact (add_le_add hh.2 zhi).trans h

#print axioms gBounds_sound
end MultinomialLocalization.IntervalArithmetic

/-! ## CertificateEngine -/

namespace MultinomialLocalization.IntervalArithmetic

def grid : ℕ := 2^30
def unit : ℤ := 2^1200

structure Endpoint where
  highMass : Array ℤ
  centeredMeanLower : ℤ
  tieLower : ℤ
  absoluteMoment : Array Bounds

/-- Compute the endpoint data with exact integer arithmetic. -/
def endpoint (z : ℕ) : Endpoint := Id.run do
  let kmax := if z ≤ 16*grid then 64 else 2*((z+grid-1)/grid)+16
  let seed := expBounds unit z grid
  let mut low := seed.lo
  let mut high := seed.hi
  let mut masses := #[high]
  let mut moments : Array Bounds := #[]
  let mut cdfLo := 0
  let mut cdfHi := 0
  let mut same := 0
  let mut one := 0
  for k in [0:kmax+1] do
    cdfLo := cdfLo + low
    cdfHi := cdfHi + high
    let w : ℤ := k*grid - (z:ℤ)
    let a := (2*cdfLo-unit)*w
    let b := (2*cdfHi-unit)*w
    moments := moments.push ⟨(min a b + 2*z*low)/grid,roundUp (max a b + 2*z*high) grid⟩
    let next := scaleRound ⟨low,high⟩ z ((k+1)*grid)
    same := same + low^2
    one := one + low*next.lo
    low := next.lo
    high := next.hi
    masses := masses.push high
  same := (same+low^2)/unit
  one := one/unit
  return ⟨masses,2*z*(same+one)/grid,same,moments⟩

/-- Upper endpoint for the score on one interval, in units of 2^(-1200). -/
def profileCeiling (l r : ℕ) (left right : Endpoint) : ℤ := Id.run do
  let width := roundUp ((r-l:ℕ)*unit) grid
  let center := left.centeredMeanLower
  let mut total := 0
  for k in [0:left.absoluteMoment.size] do
    let g := left.absoluteMoment[k]?.getD ⟨0,0⟩
    let x := max (g.lo-center).natAbs (g.hi-center).natAbs + (width:ℤ)
    let mass := max (left.highMass[k]?.getD 0) (right.highMass[k]?.getD 0)
    total := total + mass*x^2
  let j := left.absoluteMoment.size
  if !(2*r*(j+1)^2 ≤ grid*(j+1)*j^2) then return 2*unit
  let deviation := (j:ℤ)*unit + roundUp (r*unit) grid + center
  total := total + 2*(right.highMass[j]?.getD 0)*deviation^2
  return 2*unit - (center^2*grid)/(r*unit) - (4*right.tieLower^2)/unit
      + roundUp (2*total*grid) (l*unit^2)

def threshold : ℤ := 105226*unit/100000

def checkSmall : ℕ → ℕ → ℕ → Endpoint → Endpoint → Option (ℕ × ℤ)
  | 0,_,_,_,_ => none
  | fuel+1,l,r,a,b =>
    let u := profileCeiling l r a b
    if u < threshold then some (1,u) else
    let m := (l+r)/2
    if m=l then none else do
      let c := endpoint m
      let (n,x) ← checkSmall fuel l m a c
      let (k,y) ← checkSmall fuel m r c b
      return (n+k,max x y)

def certify (stop : ℕ := 400) : Option (ℕ × ℤ) := do
  let mut count := 0
  let mut upper := 0
  for i in [0:min stop 16] do
    let l := max (grid/64) (i*grid)
    let r := (i+1)*grid
    let (n,u) ← checkSmall 30 l r (endpoint l) (endpoint r)
    count := count+n
    upper := max upper u
  let e := endpoint (16*grid)
  let mut previous := profileCeiling (16*grid) (16*grid) e e
  for j in [257:16*stop+1] do
    let l := j*grid/16
    let a := endpoint l
    let here := profileCeiling l l a a
    let bound := max previous here + roundUp (158*unit*16) (2048*(j-1):ℕ)
    if threshold ≤ bound then return ← none
    count := count+1
    upper := max upper bound
    previous := here
  return (count,roundUp (upper*10^9) unit)

end MultinomialLocalization.IntervalArithmetic

/-! ## PoissonJumpLaw -/

namespace OMA.PoissonJumpLaw

open MeasureTheory ProbabilityTheory BanicFourier
open scoped NNReal BigOperators

noncomputable def markedLaw {ι : Type*} [Fintype ι] (rate : ι → ℝ≥0) (J : ι → ℤ × ℤ) :
    Measure (ℤ × ℤ) :=
  (Measure.pi (fun i => poissonMeasure (rate i))).map (fun v : ι → ℕ => ∑ i, v i • J i)

instance {ι : Type*} [Fintype ι] (rate : ι → ℝ≥0) (J : ι → ℤ × ℤ) :
    IsProbabilityMeasure (markedLaw rate J) :=
  Measure.isProbabilityMeasure_map (by exact Measurable.of_discrete.aemeasurable)

theorem latticeChar_nsmul (k : ℕ) (z : ℤ × ℤ) (p : ℝ × ℝ) :
    latticeChar (k • z) p = (latticeChar z p)^k := by
  induction k with
  | zero => simp [latticeChar,latticeChar1]
  | succ k ih => rw [succ_nsmul, ←latticeChar_add, ih, pow_succ]

theorem latticeChar_sum {ι : Type*} (s : Finset ι) (z : ι → ℤ × ℤ) (p : ℝ × ℝ) :
    latticeChar (∑ i ∈ s, z i) p = ∏ i ∈ s,latticeChar (z i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [latticeChar,latticeChar1]
  | insert i s hi ih => simp only [Finset.sum_insert hi,Finset.prod_insert hi,←latticeChar_add,ih]

theorem poisson_pow_integral (u : ℝ≥0) (z : ℂ) :
    (∫ n : ℕ, z^n ∂poissonMeasure u) = Complex.exp ((u:ℂ)*(z-1)) := by
  rw [integral_poissonMeasure]
  calc
    _ = ∑' n : ℕ, (Real.exp (-(u:ℝ)):ℂ)*(((u:ℂ)*z)^n/(n.factorial:ℂ)) := by
      congr 1
      funext n
      simp only [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,
        Complex.ofReal_natCast,mul_pow]
      ring
    _ = (Real.exp (-(u:ℝ)):ℂ)*Complex.exp ((u:ℂ)*z) := by
      rw [tsum_mul_left,(NormedSpace.expSeries_div_hasSum_exp ((u:ℂ)*z)).tsum_eq,
        Complex.exp_eq_exp_ℂ]
    _ = _ := by rw [Complex.ofReal_exp,←Complex.exp_add];congr 1;push_cast;ring

/-- The lattice transform of a linear combination of independent Poisson counts. -/
theorem marked_transform {ι : Type*} [Fintype ι] (rate : ι → ℝ≥0) (J : ι → ℤ × ℤ)
    (p : ℝ × ℝ) :
    latticeTransform (markedLaw rate J) p =
      Complex.exp (∑ i, (rate i:ℂ)*(latticeChar (J i) p-1)) := by
  classical
  rw [latticeTransform,markedLaw,integral_map Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aestronglyMeasurable]
  simp only [latticeChar_sum,latticeChar_nsmul]
  rw [integral_fintype_prod_eq_prod (fun i (n:ℕ) => (latticeChar (J i) p)^n)]
  simp only [poisson_pow_integral,Complex.exp_sum]

#print axioms marked_transform
end OMA.PoissonJumpLaw

/-! ## PoissonEndpointLaw -/

noncomputable section
namespace OMA.PoissonJumpLaw
open MeasureTheory ProbabilityTheory BanicFourier OMA.PoissonEdgeMix OMA.MultinomialSharedSteps
open scoped NNReal BigOperators

def markedRates (r : ℝ≥0) {s : ℝ} (hs : s ∈ Set.Icc 0 1) (i : Fin 6) : ℝ≥0 :=
  ⟨(r:ℝ)*wt s i,mul_nonneg r.2 (wt_nonneg hs i)⟩

lemma atom_eq_of_transform (r : ℝ≥0) {s : ℝ} (hs : s ∈ Set.Icc 0 1) (ν : Measure (ℤ×ℤ))
    [IsFiniteMeasure ν] (hν : ∀ p, latticeTransform ν p = Complex.exp
      ((r:ℂ)/4*fiveJumpSymbol s p.1 p.2)) (j : ℤ×ℤ) :
    ν.real {j} = poissonWalkAtom r s j := by
  have h1 := lattice_fourier_inversion ν j
  simp_rw [hν] at h1
  have h2 := (poisson_walk_inversion_atom r hs j).symm.trans h1
  have hpi : (2*Real.pi:ℂ)^2 ≠ 0 := by
    apply pow_ne_zero
    exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [mul_comm] at h2
  exact_mod_cast (mul_right_cancel₀ hpi h2).symm

lemma marked_interpolated_transform (r : ℝ≥0) {s : ℝ} (hs : s ∈ Set.Icc 0 1) (p : ℝ×ℝ) :
    latticeTransform (markedLaw (markedRates r hs) jump) p =
    Complex.exp ((r:ℂ)/4*fiveJumpSymbol s p.1 p.2) := by
  rw [marked_transform]
  congr 1
  change (∑ i, ((((r:ℝ)*wt s i):ℝ):ℂ)*(latticeChar (jump i) p-1)) = _
  have hm : ∑ i, (wt s i : ℂ) = 1 := by exact_mod_cast wt_mass s
  have hw := interpolated_symbol (1/4) s p.1 p.2
  change walkSymbol (wt s) jump p = _ at hw
  push_cast at hw ⊢
  calc
    _ = (r:ℂ)*((∑ i,(wt s i:ℂ)*latticeChar (jump i) p) - ∑ i,(wt s i:ℂ)) := by
      rw [←Finset.sum_sub_distrib,Finset.mul_sum]
      apply Finset.sum_congr rfl;intro i _;ring
    _ = _ := by change (r:ℂ)*(walkSymbol (wt s) jump p - _) = _;rw [hw,hm];ring

theorem marked_walk_atom (r : ℝ≥0) {s : ℝ} (hs : s ∈ Set.Icc 0 1) (j : ℤ×ℤ) :
    (markedLaw (markedRates r hs) jump).real {j} = poissonWalkAtom r s j :=
  atom_eq_of_transform r hs _ (marked_interpolated_transform r hs) j

def separate : Fin 4 → ℤ×ℤ := ![(1,0),(0,1),(-1,0),(0,-1)]
def shared : Fin 4 → ℤ×ℤ := ![(1,1),(-1,0),(0,-1),(0,0)]

theorem endpoint_disjoint (t : ℝ≥0) (z : ℤ×ℤ) :
    (markedLaw (fun _ => t) separate).real {z} = poissonWalkAtom (4*t) 0 z := by
  apply atom_eq_of_transform _ (by constructor <;> norm_num)
  intro p
  rw [marked_transform]
  change Complex.exp (∑ i:Fin 4,(t:ℂ)*(latticeChar (separate i) p-1)) =
    Complex.exp (((↑(4*t:ℝ≥0)):ℂ)/4* ∑ i: Fin 5,
      ((![1-(0:ℝ),1-0,1,1,0] i:ℝ):ℂ)*(Complex.exp (((![p.1,p.2,-p.1,-p.2,p.1+p.2] i:ℝ):ℂ)*Complex.I)-1))
  congr 1
  simp [separate,Fin.sum_univ_succ,latticeChar,latticeChar1,add_mul,Complex.exp_add,
    mul_comm Complex.I,Complex.exp_neg] <;> ring

theorem endpoint_shared (t : ℝ≥0) (z : ℤ×ℤ) :
    (markedLaw (fun _ => t) shared).real {z} = poissonWalkAtom (4*t) 1 z := by
  apply atom_eq_of_transform _ (by constructor <;> norm_num)
  intro p
  rw [marked_transform]
  change Complex.exp (∑ i:Fin 4,(t:ℂ)*(latticeChar (shared i) p-1)) =
    Complex.exp (((↑(4*t:ℝ≥0)):ℂ)/4* ∑ i: Fin 5,
      ((![1-(1:ℝ),1-1,1,1,1] i:ℝ):ℂ)*(Complex.exp (((![p.1,p.2,-p.1,-p.2,p.1+p.2] i:ℝ):ℂ)*Complex.I)-1))
  congr 1
  simp [shared,Fin.sum_univ_succ,latticeChar,latticeChar1,add_mul,Complex.exp_add,
    mul_comm Complex.I,Complex.exp_neg] <;> ring

#print axioms marked_walk_atom
#print axioms endpoint_disjoint
#print axioms endpoint_shared

end OMA.PoissonJumpLaw
end

/-! ## PoissonEdgeExpectation -/

noncomputable section
namespace OMA.PoissonJumpLaw
open MeasureTheory ProbabilityTheory BanicFourier OMA.PoissonEdgeMix OMA.MultinomialSharedSteps
open scoped NNReal BigOperators

theorem walk_atom_hasSum {ι : Type*} [Fintype ι] (a b : ι → ℝ) (δ : ι → ℤ×ℤ)
    (s : ℝ) (m : ℕ) (x : ℤ×ℤ) (f : ℤ×ℤ→ℝ) :
    HasSum (fun z => walk a b δ (atom z) s m x * f z) (walk a b δ f s m x) := by
  induction m generalizing x with
  | zero =>
    have h := hasSum_ite_eq' x (f x)
    convert h using 1
    · funext z
      by_cases hz : x=z
      · subst z; simp [atom,walk]
      · simp [atom,walk,hz]
    · rfl
  | succ m ih =>
    have h := hasSum_sum (s:=Finset.univ) (fun i _ =>
      (ih (x+δ i)).mul_left (a i+s*b i))
    simpa only [walk,step,Finset.sum_mul,mul_assoc] using h

lemma edge_nonneg (x : ℤ×ℤ) : 0 ≤ edgeProduct x := by
  unfold edgeProduct absZ; positivity

lemma coord_step (x : ℤ) (v : ℤ) (hv : |v| ≤ 1) : absZ (x+v) ≤ absZ x+1 := by
  unfold absZ; exact_mod_cast (abs_add_le x v).trans (add_le_add_right hv _)

lemma walk_edge_range {s : ℝ} (hs : s ∈ Set.Icc 0 1) (m : ℕ) (x : ℤ×ℤ) :
    let w := walk (disjoint (1/4)) (MultinomialSharedSteps.slope (1/4)) jump edgeProduct s m x
    0 ≤ w ∧ w ≤ (absZ x.1 + m)*(absZ x.2 + m) := by
  dsimp only
  induction m generalizing x with
  | zero => exact ⟨edge_nonneg _,by simp [walk,edgeProduct]⟩
  | succ m ih =>
    change 0 ≤ ∑ i, wt s i * walk _ _ jump edgeProduct s m (x+jump i) ∧
      (∑ i, wt s i * walk _ _ jump edgeProduct s m (x+jump i)) ≤ _
    constructor
    · exact Finset.sum_nonneg (fun i _ => mul_nonneg (wt_nonneg hs i) (ih _).1)
    · let B := (absZ x.1 + ↑(m+1 : ℕ))*(absZ x.2+ ↑(m+1 : ℕ))
      calc
        _ ≤ ∑ i, wt s i * B := by
          apply Finset.sum_le_sum;intro i _
          apply mul_le_mul_of_nonneg_left _ (wt_nonneg hs i)
          apply (ih _).2.trans
          have h₁ : |(jump i).1| ≤ 1 := by fin_cases i <;> norm_num [jump]
          have h₂ : |(jump i).2| ≤ 1 := by fin_cases i <;> norm_num [jump]
          apply mul_le_mul
          · simp only [Prod.fst_add,Nat.cast_add,Nat.cast_one]; linarith [coord_step x.1 (jump i).1 h₁]
          · simp only [Prod.snd_add,Nat.cast_add,Nat.cast_one]; linarith [coord_step x.2 (jump i).2 h₂]
          · unfold absZ; positivity
          · unfold absZ; positivity
        _ = B := by rw [←Finset.sum_mul,wt_mass,one_mul]

lemma poisson_square_moment (r : ℝ≥0) :
    Summable (fun m : ℕ => μ r m * (m:ℝ)^2) := by
  have h1 : Summable (fun m:ℕ => μ r m * (m:ℝ)) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [mass_shift] using (mass_hasSum r).summable.mul_left (r:ℝ)
  apply (summable_nat_add_iff 1).mp
  have h := (h1.add (mass_hasSum r).summable).mul_left (r:ℝ)
  apply h.congr
  intro m
  rw [pow_two,←mul_assoc,mass_shift]
  push_cast;ring

lemma mix_edge_summable (r : ℝ≥0) {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    Summable (fun m : ℕ => μ r m * avg s m edgeProduct) := by
  apply Summable.of_nonneg_of_le _ _ (poisson_square_moment r)
  · intro m;exact mul_nonneg (mass_zero_le r m) (walk_edge_range hs m (0,0)).1
  · intro m;apply mul_le_mul_of_nonneg_left _ (mass_zero_le r m)
    simpa [avg,absZ,pow_two] using (walk_edge_range hs m (0,0)).2

theorem walk_edge_expectation (r : ℝ≥0) {s : ℝ} (hs : s ∈ Set.Icc 0 1)
    (ν : Measure (ℤ×ℤ)) [IsFiniteMeasure ν] (hν : ∀ z,ν.real {z} = poissonWalkAtom r s z) :
    Integrable edgeProduct ν ∧
    (∫ z,edgeProduct z ∂ν) = ∑' m, μ r m * avg s m edgeProduct := by
  let F := fun (m:ℕ) (z:ℤ×ℤ) => μ r m * avg s m (atom z) * edgeProduct z
  have hrow (m:ℕ) : HasSum (F m) (μ r m * avg s m edgeProduct) := by
    simpa only [F,avg,mul_assoc] using (walk_atom_hasSum (disjoint (1/4))
      (MultinomialSharedSteps.slope (1/4)) jump s m (0,0) edgeProduct).mul_left (μ r m)
  have hcol (z:ℤ×ℤ) : HasSum (fun m=>F m z) (ν.real {z} * edgeProduct z) := by
    rw [hν];exact (poisson_atom_summable r hs z).hasSum.mul_right _
  have hn (q:ℕ×(ℤ×ℤ)) : 0 ≤ F q.1 q.2 := by
    have h := walk_unit_range hs q.1 (atom q.2)
      (by intro y;unfold atom;split <;> norm_num) (0,0)
    exact mul_nonneg (mul_nonneg (mass_zero_le r q.1) h.1) (edge_nonneg _)
  have hdouble : Summable (Function.uncurry F) := (summable_prod_of_nonneg hn).2
    ⟨fun m=>(hrow m).summable, by simpa only [(hrow _).tsum_eq] using mix_edge_summable r hs⟩
  have hweights : Summable (fun z=>ν.real {z} * edgeProduct z) := by
    have hh := ((summable_prod_of_nonneg (fun q => hn q.swap)).1 hdouble.prod_symm).2
    simpa only [Prod.swap, (hcol _).tsum_eq] using hh
  have hi : Integrable edgeProduct ν := by
    suffices h : Integrable edgeProduct (Measure.sum (fun z : ℤ×ℤ =>
      (ν {z}) • Measure.dirac z)) by simpa only [Measure.sum_smul_dirac] using h
    apply integrable_sum_dirac (fun _ => measure_ne_top _ _)
    simpa only [Real.norm_eq_abs,abs_of_nonneg (edge_nonneg _),measureReal_def] using hweights
  refine ⟨hi,?_⟩
  rw [integral_countable hi]
  simpa only [smul_eq_mul, (hcol _).tsum_eq, (hrow _).tsum_eq]
    using hdouble.tsum_comm

#print axioms walk_edge_expectation
end OMA.PoissonJumpLaw
end

/-! ## FiveJumpTailIntegral -/

namespace MultinomialLinearMode.PoissonTail
open Real Set MeasureTheory

noncomputable def cutoffPoisson (s h : ℝ) (x : ℝ×ℝ) : ℝ :=
  if |x.1/h| ≤ π ∧ |x.2/h| ≤ π then poissonIntegrand s h x else 0

theorem fiveRadiusBounds {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (u v : ℝ) :
    let r := radius s (u,v)
    r^2 = jumpNormSq s u v ∧ |u| ≤ r ∧ |v| ≤ r ∧ |u+v| ≤ r := by
  let r := radius s (u,v)
  have hr : 0 ≤ r := sqrt_nonneg _
  have h := jumpFormsSquared hs hs' u v
  have hsq : r^2 = jumpNormSq s u v := sq_sqrt ((sq_nonneg _).trans h.1)
  have hg (y : ℝ) (hy : y^2 ≤ jumpNormSq s u v) : |y| ≤ r := by
    apply (sq_le_sq₀ (abs_nonneg _) hr).mp
    rwa [sq_abs,hsq]
  exact ⟨hsq,hg _ h.1, hg _ h.2.1,hg _ h.2.2⟩

theorem cutoffBound {s h : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hh : 0 < h) (x : ℝ×ℝ) :
    |cutoffPoisson s h x| ≤ exp (-((1/15):ℝ)*(radius s x)^2) := by
  obtain ⟨u,v⟩ := x
  have hx := fiveRadiusBounds hs hs' u v
  unfold cutoffPoisson
  dsimp only
  split_ifs with hUV
  · rw [poissonIntegrand,abs_mul,abs_of_pos (exp_pos _)]
    refine (mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)).trans ?_
    have hd := planarDamping hUV.1 hUV.2 hs hs' (sq_nonneg h)
    change exp (realPhase s h u v) ≤ _
    unfold realPhase
    rw [add_div]
    refine hd.trans_eq ?_
    congr 1
    rw [hx.1]
    unfold jumpNormSq
    field_simp
  · rw [abs_zero]
    exact (exp_pos _).le

theorem outerFirstPoly {s h u v : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hh : 20 ≤ h)
    (hrh : h ≤ radius s (u,v)) :
    |1+firstPoly s u v/h^2| ≤ (radius s (u,v))^6 := by
  let r := radius s (u,v)
  have hr : 2 ≤ r := by dsimp [r]; linarith
  have hr0 : 0 ≤ r := by linarith
  obtain ⟨_,hu,hv,hz⟩ := fiveRadiusBounds hs hs' u v
  change |u| ≤ r at hu
  change |v| ≤ r at hv
  change |u+v| ≤ r at hz
  have h4 (w : ℝ) (hw : |w| ≤ r) : w^4 ≤ r^4 := by
    have hz := pow_le_pow_left₀ (abs_nonneg w) hw 4
    rwa [show (4:ℕ)=2*2 by decide, pow_mul, sq_abs, ←pow_mul] at hz
  have h4u := h4 u hu
  have h4v := h4 v hv
  have h4z := h4 (u+v) hz
  have hq : quarticJump s u v ≤ 5*r^4 := by
    unfold quarticJump
    calc
      _ ≤ 2*(r^4+r^4)+1*r^4 := by
        gcongr <;> linarith
      _ = _ := by ring
  have hc : |cubicJump s u v| ≤ 3*r^3 := by
    unfold cubicJump
    simp only [abs_mul,abs_of_nonneg hs,abs_of_pos (by norm_num : (0:ℝ) < 3)]
    calc
      _ ≤ 3*1*r*r*r := by gcongr
      _ = _ := by ring
  have hr3 : r ≤ r^3/2 := by
    have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hr 2
    nlinarith [mul_nonneg hr0 (show 0 ≤ r^2-2 by nlinarith)]
  have hl : |u+v-cubicJump s u v/6| ≤ r^3 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<6)]
    linarith
  have hl2 := pow_le_pow_left₀ (abs_nonneg _) hl 2
  rw [sq_abs] at hl2
  have hq0 : 0 ≤ quarticJump s u v := by
    unfold quarticJump
    have : 0 ≤ 2-s := by linarith
    positivity
  have hP : |firstPoly s u v| ≤ 5*r^4/24 + r^6/2 := by
    unfold firstPoly
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ quarticJump s u v/24),
      abs_of_nonneg (by positivity : 0 ≤ (u+v-cubicJump s u v/6)^2/2)]
    nlinarith
  have hh2 : 1 ≤ h^2 := by nlinarith [sq_nonneg (h-1)]
  have h4le : r^4 ≤ r^6 := by
    have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hr 2
    nlinarith [mul_nonneg (show 0 ≤ r^4 by positivity) (show 0 ≤ r^2-1 by nlinarith)]
  have h6 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hr 6
  calc
    _ ≤ |(1:ℝ)| + |firstPoly s u v/h^2| := abs_add_le _ _
    _ ≤ 1 + |firstPoly s u v| := by
      rw [abs_one,abs_div,abs_of_nonneg (sq_nonneg h)]
      gcongr
      exact div_le_self (abs_nonneg _) hh2
    _ ≤ _ := by nlinarith

theorem fiveJumpNormalizedRemainder {s h : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hh : 20 ≤ h) :
    |normalizer s * (∫ x, cutoffPoisson s h x - gaussComparison s h x)| ≤ 27/(h^2)^2 := by
  have hh0 : 0 < h := by linarith
  have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 20) hh 2
  norm_num at ht
  apply integratedErrorBound hs hs' ht
  intro x
  obtain ⟨u,v⟩ := x
  let r := radius s (u,v)
  have hr : 0 ≤ r := sqrt_nonneg _
  change |cutoffPoisson s h (u,v)-gaussComparison s h (u,v)| ≤
      exp (-(11/24)*r^2)*radialError r/(h^2)^2 +
        (r^16*exp (-((1/15):ℝ)*r^2)+r^22*exp (-((1/2):ℝ)*r^2))/(h^2)^8
  by_cases hri : r ≤ h
  · have hg := fiveRadiusBounds hs hs' u v
    have hcut (y : ℝ) (hy : |y| ≤ r) : |y/h| ≤ π := by
      rw [abs_div,abs_of_pos hh0]
      refine le_trans ((div_le_one hh0).2 (hy.trans hri)) ?_
      linarith [pi_gt_three]
    rw [cutoffPoisson,if_pos ⟨hcut _ hg.2.1,hcut _ hg.2.2.1⟩]
    have hi := innerFiveJump hs hs' hh0 (u,v) hri
    refine hi.trans ?_
    change _/h^4 ≤ _/(h^2)^2+_
    rw [show (h^2)^2=h^4 by ring]
    apply le_add_of_nonneg_right
    positivity
  · have hrh := (lt_of_not_ge hri).le
    have hp := cutoffBound hs hs' hh0 (u,v)
    have hq := outerFirstPoly hs hs' hh hrh
    have h16 := pow_le_pow_left₀ hh0.le hrh 16
    have hb : |gaussComparison s h (u,v)| ≤ exp (-((1/2):ℝ)*r^2)*r^6 := by
      rw [gaussComparison, abs_mul,abs_of_pos (exp_pos _)]
      change exp (-r^2/2)*_ ≤ _
      rw [show -r^2/2 = -((1/2):ℝ)*r^2 by ring]
      exact mul_le_mul_of_nonneg_left hq (exp_pos _).le
    have he := (abs_sub (cutoffPoisson s h (u,v)) (gaussComparison s h (u,v))).trans (add_le_add hp hb)
    refine he.trans ((le_add_of_nonneg_left ?_).trans' ?_)
    · unfold radialError
      positivity
    · apply (le_div_iff₀ (by positivity)).2
      calc
        _ ≤ (exp (-((1/15):ℝ)*r^2)+exp (-((1/2):ℝ)*r^2)*r^6)*r^16 := by
          change (_+_)*(h^2)^8 ≤ _
          rw [show (h^2)^8 = h^16 by ring]
          exact mul_le_mul_of_nonneg_left h16 (by positivity)
        _ = _ := by ring

#print axioms fiveJumpNormalizedRemainder
end MultinomialLinearMode.PoissonTail

/-! ## PoissonEdgeMoments -/

namespace OMA.JointPoisson

open MeasureTheory ProbabilityTheory
open scoped NNReal

private noncomputable def raw (k : ℕ) (v : ℝ) : ℝ :=
  match k with
  | 0 => 1
  | 1 => v
  | 2 => v^2+v
  | 3 => v^3+3*v^2+v
  | 4 => v^4+6*v^3+7*v^2+v
  | _ => 0

private theorem raw_sum (u : ℝ≥0) (k : ℕ) (hk : k ≤ 4) :
    HasSum (fun n : ℕ => (poissonMeasure u).real {n} * (n:ℝ)^k) (raw k u) := by
  have h := OMA.OccupancyScores.poisson_factorial_moments u
  interval_cases k
  · simpa [raw,Nat.descFactorial] using h 0
  · simpa [raw,Nat.descFactorial] using h 1
  · convert! (h 2).add (h 1) using 1
    · funext n; rcases n with _|n <;> simp [Nat.descFactorial] <;> ring
    · simp [raw]
  · convert! ((h 3).add ((h 2).mul_left 3)).add (h 1) using 1
    · funext n; rcases n with _|_|n <;> simp [Nat.descFactorial] <;> ring
    · simp [raw]
  · convert! (((h 4).add ((h 3).mul_left 6)).add ((h 2).mul_left 7)).add (h 1) using 1
    · funext n; rcases n with _|_|_|n <;> simp [Nat.descFactorial] <;> ring
    · simp [raw]

private theorem eval_pow_integral {r : ℕ} (u : ℝ≥0) (i : Fin r) (k : ℕ) (hk : k ≤ 4) :
    (∫ x, (x i : ℝ)^k ∂(law r u)) = raw k u := by
  have eval : HasLaw (fun x : Counts r => x i) (poissonMeasure u) (law r u) :=
    ⟨(measurable_pi_apply i).aemeasurable,(measurePreserving_eval (fun _ : Fin r => poissonMeasure u) i).map_eq⟩
  calc
    _ = ∫ n : ℕ, (n : ℝ)^k ∂(poissonMeasure u) :=
      eval.integral_comp (f:=fun (n : ℕ) => (n:ℝ)^k) (Measurable.of_discrete.aestronglyMeasurable)
    _ = _ := by
      rw [integral_poissonMeasure]
      simpa only [smul_eq_mul, poissonMeasure_real_singleton] using (raw_sum u k hk).tsum_eq

private theorem eval_le_total {r : ℕ} (x : Counts r) (i : Fin r) : (x i : ℝ) ≤ (total x:ℝ) := by
  exact_mod_cast Finset.single_le_sum (f := x) (fun j _ => Nat.zero_le (x j)) (Finset.mem_univ i)

private theorem mixed_bound {r : ℕ} (i j : Fin r) (x : Counts r) (a b : ℕ) :
    |(x i : ℝ)^a * (x j : ℝ)^b| ≤ 1*((total x:ℝ)+1)^(a+b) := by
  rw [abs_of_nonneg (by positivity),one_mul,pow_add]
  apply mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [eval_le_total x i]) _)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [eval_le_total x j]) _) <;> positivity

private theorem mixed_integral {r : ℕ} (u : ℝ≥0) {i j : Fin r} (hij : i ≠ j)
    (a b : ℕ) (ha : a ≤ 4) (hb : b ≤ 4) :
    (∫ x, (x i : ℝ)^a * (x j : ℝ)^b ∂(law r u)) = raw a u * raw b u := by
  let X : Fin r → Counts r → ℕ := fun z x => x z
  have hi : iIndepFun X (law r u) :=
    iIndepFun_pi (μ := fun _ : Fin r => poissonMeasure u) (X := fun _ => id) (fun _ => aemeasurable_id)
  have h := (hi.indepFun hij).integral_fun_comp_mul_comp (f:=fun n:ℕ => (n:ℝ)^a)
    (g:=fun n:ℕ => (n:ℝ)^b) (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
    (Measurable.of_discrete.aestronglyMeasurable) (Measurable.of_discrete.aestronglyMeasurable)
  simpa only [X, eval_pow_integral u i a ha, eval_pow_integral u j b hb] using h

private theorem difference_power {r : ℕ} (u : ℝ≥0) (hu : 0 < (u:ℝ)) {i j : Fin r} (hij : i ≠ j)
    (k : ℕ) (hk : k ≤ 4) :
    (∫ x, ((x i : ℝ)-(x j : ℝ))^k ∂(law r u)) =
    ∑ a ∈ Finset.range (k+1), ((-1:ℝ)^(a+k)*(k.choose a:ℝ))*(raw a u * raw (k-a) u) := by
  let C : ℕ → ℝ := fun a => (-1:ℝ)^(a+k)*(k.choose a:ℝ)
  let H : ℕ → Counts r → ℝ := fun a x => (x i:ℝ)^a * (x j:ℝ)^(k-a)
  have hx (x : Counts r) : ((x i:ℝ)-(x j:ℝ))^k = ∑ a ∈ Finset.range (k+1), C a*H a x := by
    rw [sub_pow]; apply Finset.sum_congr rfl
    intro a _
    dsimp [H,C]
    ring
  simp_rw [hx]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro a ha
    rw [integral_const_mul, show (∫ x, H a x ∂law r u) = _ from
      mixed_integral u hij a (k-a) (by have := Finset.mem_range.mp ha; omega) (by omega)]
  · intro a _
    exact (integrable_polygrowth u hu (a+(k-a)) 1 (mixed_bound i j · a (k-a))).const_mul (C a)

/-- Actual equal-mean independent Skellam second and fourth moments, for
any two distinct coordinates of the full Poisson sample. -/
theorem difference_moments {r : ℕ} (u : ℝ≥0) (hu : 0 < (u:ℝ)) {i j : Fin r} (hij : i ≠ j) :
    (∫ x, ((x i : ℝ)-(x j : ℝ))^2 ∂(law r u)) = 2*(u:ℝ) ∧
    (∫ x, ((x i : ℝ)-(x j : ℝ))^4 ∂(law r u)) = 2*(u:ℝ)+12*(u:ℝ)^2 := by
  constructor
  · rw [difference_power u hu hij 2 (by decide)]
    norm_num [Finset.sum_range_succ, raw, Nat.choose] <;> ring
  · rw [difference_power u hu hij 4 (by decide)]
    norm_num [Finset.sum_range_succ, raw, Nat.choose] <;> ring

#print axioms difference_moments
end OMA.JointPoisson

/-! ## SkellamMoment -/

namespace OMA.SkellamEdge

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal
open OccupancyAbsoluteMoment

lemma nat_integrable (r : ℝ≥0) : Integrable (fun k : ℕ => (k:ℝ)) (poissonMeasure r) := by
  apply integrable_poissonMeasure_iff.mpr
  simpa only [Real.norm_natCast,mass,poissonMeasure_real_singleton,mul_comm] using (first_moment r).summable

lemma unit_integrable {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {f : α → ℝ} (hf : ∀ a, |f a| ≤ 1) : Integrable f μ :=
  Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (Filter.Eventually.of_forall hf)

lemma stein (r : ℝ≥0) (g : ℕ → ℝ) (hg : ∀ k, |g k| ≤ 1) :
    (∫ k : ℕ, (k:ℝ)*g k ∂poissonMeasure r) = r * (∫ k : ℕ, g (k+1) ∂poissonMeasure r) := by
  have hi := hasSum_integral_poissonMeasure (unit_integrable (poissonMeasure r) (fun k => hg (k+1)))
  have hi' : HasSum (fun k : ℕ => mass r k*g (k+1)) (∫ k, g (k+1) ∂poissonMeasure r) := by
    simpa only [mass,poissonMeasure_real_singleton,smul_eq_mul] using hi
  have hh : HasSum (fun k : ℕ => mass r k*((k:ℝ)*g k)) ((r:ℝ)*(∫ k, g (k+1) ∂poissonMeasure r)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one,Nat.cast_zero,zero_mul,mul_zero,sub_zero]
    convert! hi'.mul_left (r:ℝ) using 1
    funext k
    calc
      _ = (((k+1:ℕ):ℝ)*mass r (k+1))*g (k+1) := by ring
      _ = _ := by rw [recurrence];ring
  rw [integral_poissonMeasure]
  simpa only [mass,poissonMeasure_real_singleton,smul_eq_mul] using hh.tsum_eq

def shift1 (a : ℕ × ℕ) : ℕ × ℕ := (a.1+1,a.2)
def shift2 (a : ℕ × ℕ) : ℕ × ℕ := (a.1,a.2+1)

lemma bounded_n1 (r : ℝ≥0) (f : ℕ × ℕ → ℝ) (hf : ∀ a, |f a| ≤ 1) :
    Integrable (fun a => (a.1:ℝ)*f a) (pairLaw r) := by
  apply ((nat_integrable r).comp_fst (poissonMeasure r)).mono' Measurable.of_discrete.aestronglyMeasurable
  filter_upwards with a
  simpa only [Real.norm_eq_abs,abs_mul,Nat.abs_cast] using mul_le_of_le_one_right (by positivity : 0 ≤ (a.1:ℝ)) (hf a)

lemma bounded_n2 (r : ℝ≥0) (f : ℕ × ℕ → ℝ) (hf : ∀ a, |f a| ≤ 1) :
    Integrable (fun a => (a.2:ℝ)*f a) (pairLaw r) := by
  apply ((nat_integrable r).comp_snd (poissonMeasure r)).mono' Measurable.of_discrete.aestronglyMeasurable
  filter_upwards with a
  simpa only [Real.norm_eq_abs,abs_mul,Nat.abs_cast] using mul_le_of_le_one_right (by positivity : 0 ≤ (a.2:ℝ)) (hf a)

lemma stein_pair_first (r : ℝ≥0) (f : ℕ × ℕ → ℝ) (hf : ∀ a, |f a| ≤ 1) :
    (∫ a, (a.1:ℝ)*f a ∂pairLaw r) = r * ∫ a, f (shift1 a) ∂pairLaw r := by
  rw [integral_prod_symm _ (bounded_n1 r f hf),integral_prod_symm _ (unit_integrable (pairLaw r) (fun a => hf (shift1 a)))]
  simp_rw [show ∀ y : ℕ, (∫ x : ℕ, (x:ℝ)*f (x,y) ∂poissonMeasure r) = r*(∫ x : ℕ, f (x+1,y) ∂poissonMeasure r) from fun y => stein r _ (fun x => hf (x,y))]
  rw [integral_const_mul]
  rfl

lemma stein_pair_second (r : ℝ≥0) (f : ℕ × ℕ → ℝ) (hf : ∀ a, |f a| ≤ 1) :
    (∫ a, (a.2:ℝ)*f a ∂pairLaw r) = r * ∫ a, f (shift2 a) ∂pairLaw r := by
  rw [integral_prod _ (bounded_n2 r f hf),integral_prod _ (unit_integrable (pairLaw r) (fun a => hf (shift2 a)))]
  simp_rw [show ∀ x : ℕ, (∫ y : ℕ, (y:ℝ)*f (x,y) ∂poissonMeasure r) = r*(∫ y : ℕ, f (x,y+1) ∂poissonMeasure r) from fun x => stein r _ (fun y => hf (x,y))]
  rw [integral_const_mul]
  rfl

def gtI (a : ℕ × ℕ) : ℝ := if a.2 < a.1 then 1 else 0
def atomI (j : ℤ) (a : ℕ × ℕ) : ℝ := if diff a = j then 1 else 0
lemma gtBound (a : ℕ × ℕ) : |gtI a| ≤ 1 := by unfold gtI;split <;> norm_num
lemma atomBound (j : ℤ) (a : ℕ × ℕ) : |atomI j a| ≤ 1 := by unfold atomI;split <;> norm_num

lemma shift_indicator (a : ℕ × ℕ) : gtI (shift1 a) - gtI (shift2 a) = atomI 0 a + atomI 1 a := by
  rcases a with ⟨n,m⟩
  change ((if m<n+1 then (1:ℝ) else 0) - (if m+1<n then (1:ℝ) else 0)) = ((if (n:ℤ)-(m:ℤ)=0 then (1:ℝ) else 0) + (if (n:ℤ)-(m:ℤ)=1 then (1:ℝ) else 0))
  by_cases h0 : n=m
  · have h1 : ¬ (m+1<n) := by omega
    have h2 : m<n+1 := by omega
    have h3 : (n:ℤ)-(m:ℤ)=0 := by omega
    have h4 : ¬ ((n:ℤ)-(m:ℤ)=1) := by omega
    rw [if_pos h2,if_neg h1,if_pos h3,if_neg h4];norm_num
  by_cases h1 : n=m+1
  · have h2 : m<n+1 := by omega
    have h3 : ¬ (m+1<n) := by omega
    have h4 : ¬ ((n:ℤ)-(m:ℤ)=0) := by omega
    have h5 : (n:ℤ)-(m:ℤ)=1 := by omega
    rw [if_pos h2,if_neg h3,if_neg h4,if_pos h5];norm_num
  have h4 : ¬ ((n:ℤ)-(m:ℤ)=0) := by omega
  have h5 : ¬ ((n:ℤ)-(m:ℤ)=1) := by omega
  rw [if_neg h4,if_neg h5]
  by_cases h : m<n+1
  · rw [if_pos h,if_pos (by omega : m+1<n)];norm_num
  · rw [if_neg h,if_neg (by omega : ¬ (m+1<n))];norm_num

theorem skellam_abs_mean (r : ℝ≥0) :
    (∫ a, |(a.1:ℝ)-(a.2:ℝ)| ∂pairLaw r) = 2*(r:ℝ)*w r := by
  let L (a : ℕ × ℕ) := (a.1:ℝ)*gtI a - (a.2:ℝ)*gtI a
  have Li : Integrable L (pairLaw r) := (bounded_n1 r gtI gtBound).sub (bounded_n2 r gtI gtBound)
  have hp (a : ℕ × ℕ) : |(a.1:ℝ)-(a.2:ℝ)| = L a + L a.swap := by
    rcases a with ⟨n,m⟩
    simp only [L,gtI,Prod.swap]
    rcases lt_trichotomy n m with hn|he|hm
    · simp [hn,not_lt.mpr hn.le,abs_of_nonpos (show (n:ℝ)-(m:ℝ) ≤ 0 by exact sub_nonpos.mpr (by exact_mod_cast hn.le))]
    · simp [he]
    · simp [hm,not_lt.mpr hm.le,abs_of_nonneg (show 0 ≤ (n:ℝ)-(m:ℝ) by exact sub_nonneg.mpr (by exact_mod_cast hm.le))]
  have hs : (∫ a, L a ∂pairLaw r) = (r:ℝ)*w r := by
    dsimp only [L]
    rw [integral_sub (bounded_n1 r gtI gtBound) (bounded_n2 r gtI gtBound),stein_pair_first r gtI gtBound,stein_pair_second r gtI gtBound,←mul_sub]
    congr 1
    rw [←integral_sub (unit_integrable _ (fun a => gtBound (shift1 a))) (unit_integrable _ (fun a => gtBound (shift2 a)))]
    simp_rw [shift_indicator]
    rw [integral_add (unit_integrable _ (atomBound 0)) (unit_integrable _ (atomBound 1)),w,p0_poisson,p1_poisson]
    rfl
  simp_rw [hp]
  change (∫ a, L a + (L ∘ Prod.swap) a ∂pairLaw r) = _
  rw [integral_add Li Li.swap]
  have hswap : (∫ a, (L ∘ Prod.swap) a ∂pairLaw r) = ∫ a, L a ∂pairLaw r := integral_prod_swap L
  rw [hswap,hs]
  ring

theorem skellam_abs_integrable (r : ℝ≥0) :
    Integrable (fun a : ℕ × ℕ => |(a.1:ℝ)-(a.2:ℝ)|) (pairLaw r) :=
  (((nat_integrable r).comp_fst (poissonMeasure r)).sub ((nat_integrable r).comp_snd (poissonMeasure r))).abs
#print axioms skellam_abs_integrable
#print axioms skellam_abs_mean
end OMA.SkellamEdge

/-! ## DisjointError -/

namespace BanicFourier
open MeasureTheory ProbabilityTheory Set Real OMA.MultinomialSharedSteps OMA.PoissonEdgeMix
open scoped NNReal BigOperators
noncomputable section

/-- Perturbation of the disjoint characteristic function in the interpolation parameter. -/
theorem perturbed_disjoint_power {N k : ℕ} (hN : 6 ≤ N) (hk : k ≤ 2)
    {D d : ℝ} (hD : 0 ≤ D) (hD1 : D ≤ 1)
    (hd : 0 ≤ d) (hsmall : d ≤ D^2) (hhalf : d ≤ D/2) :
    |(1-D+d)^(N-k)-exp (-(N:ℝ)*D)| ≤
      exp (-((N:ℝ)*D)/8)/N*(2*((N:ℝ)*D)^2+4*((N:ℝ)*D)) := by
  let T := D-d
  let W := (N:ℝ)*D
  have hN' : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  have hT : 0 ≤ T := by dsimp [T]; linarith
  have hT1 : T ≤ 1 := by dsimp [T]; linarith
  have hTW : (N:ℝ)*T ≤ W := mul_le_mul_of_nonneg_left (by dsimp [T];linarith) hN'.le
  have hWT : W/2 ≤ (N:ℝ)*T := by
    dsimp [T,W]; nlinarith [mul_nonneg hN'.le (sub_nonneg.mpr hhalf)]
  have hs := scaled_compare hN hk (-(T:ℂ)) (W/2) W
  have hz : ‖-(T:ℂ)‖=T := by simp [abs_of_nonneg hT]
  have he : (-(T:ℂ)).re = -T := by simp
  rw [hz,he] at hs
  have hs' := hs (by nlinarith [mul_nonneg hT (sub_nonneg.mpr hT1)]) (by linarith) hTW
  have hec : (1+ -(T:ℂ))^(N-k)-Complex.exp ((N:ℂ)* -(T:ℂ)) =
      (((1-D+d)^(N-k)-exp (-(N:ℝ)*T):ℝ):ℂ) := by
    push_cast
    dsimp [T]
    push_cast
    congr 2 <;> ring
  rw [hec,Complex.norm_real,Real.norm_eq_abs] at hs'
  have hE : |exp (-(N:ℝ)*T)-exp (-(N:ℝ)*D)| ≤ exp (-W/8)/N*W^2 := by
    have hpo : 0 ≤ (N:ℝ)*d := mul_nonneg hN'.le hd
    have hh : (-(N:ℝ)*D) = -(N:ℝ)*T+(-(N:ℝ)*d) := by dsimp [T];ring
    have hscale : exp (-(N:ℝ)*T) ≤ exp (-W/8) := exp_le_exp.mpr (by linarith [mul_nonneg hN'.le hT])
    rw [hh,exp_add,←mul_one_sub,abs_mul,abs_of_nonneg (exp_nonneg _),
      abs_of_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith)))]
    have hlin : 1-exp (-(N:ℝ)*d) ≤ (N:ℝ)*d := by linarith [Real.add_one_le_exp (-(N:ℝ)*d)]
    have hpoly : (N:ℝ)*d ≤ W^2/N := by
      apply (le_div_iff₀ hN').2
      dsimp [W]; nlinarith [mul_nonneg (sq_nonneg (N:ℝ)) (sub_nonneg.mpr hsmall)]
    calc
      _ ≤ exp (-W/8)*(W^2/N) := mul_le_mul hscale (hlin.trans hpoly)
        (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))) (exp_nonneg _)
      _ = _ := by ring
  have ee : -(W/2)/4 = -W/8 := by ring
  rw [ee] at hs'
  have hh := abs_sub_le ((1-D+d)^(N-k)) (exp (-(N:ℝ)*T)) (exp (-(N:ℝ)*D))
  change _ ≤ exp (-W/8)/N*(2*W^2+4*W)
  linarith

def disjointDelta (n : ℕ) (x : ℝ) : ℝ := 2*(1/(n:ℝ))*(1-cos x)
def disjointRate (n : ℕ) (p : ℝ×ℝ) : ℝ := disjointDelta n p.1+disjointDelta n p.2
def disjointBase (n : ℕ) (t : ℝ) (p : ℝ×ℝ) : ℝ :=
  1-disjointRate n p+t*(disjointDelta n p.1*disjointDelta n p.2)

theorem disjointDelta_bounds {n : ℕ} (hn : 16 ≤ n) (x : ℝ) (hx : |x| ≤ π) :
    0 ≤ disjointDelta n x ∧ disjointDelta n x ≤ 1/4 ∧
    ((4/π^2)*x^2)/(n:ℝ) ≤ disjointDelta n x ∧ disjointDelta n x ≤ x^2/(n:ℝ) := by
  have hn' : (16:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ)<n := by linarith
  have he : disjointDelta n x = (2*(1-cos x))/(n:ℝ) := by unfold disjointDelta;ring
  rw [he]
  refine ⟨div_nonneg (by linarith [cos_le_one x]) hn0.le, (div_le_iff₀ hn0).2 ?_,
    div_le_div_of_nonneg_right ?_ hn0.le,div_le_div_of_nonneg_right ?_ hn0.le⟩
  · linarith [neg_one_le_cos x]
  · have hsq := cos_le_one_sub_mul_cos_sq hx
    rw [show 4 / π^2*x^2=2*(2 / π^2*x^2) by ring]
    linarith
  · linarith [one_sub_sq_div_two_le_cos (x:=x)]

theorem disjoint_power_compare {N n k : ℕ} (hN : 6 ≤ N) (hn : 16 ≤ n) (hk : k ≤ 2)
    {t : ℝ} (ht : t∈Icc 0 1) {p : ℝ×ℝ} (hp : p∈square) :
    let W := ((N:ℝ)/n)*(p.1^2+p.2^2)
    |(disjointBase n t p)^(N-k)-exp (-(N:ℝ)*disjointRate n p)| ≤
      exp (-(1/(2*π^2))*W)/N*(2*W^2+4*W) := by
  let a := disjointDelta n p.1
  let b := disjointDelta n p.2
  let D := a+b
  let d := t*(a*b)
  let U := (N:ℝ)*D
  let W := ((N:ℝ)/n)*(p.1^2+p.2^2)
  have hn0 : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have hN0 : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  obtain ⟨ha,ha1,hal,hau⟩ := disjointDelta_bounds hn p.1 (abs_le.mpr hp.1)
  obtain ⟨hb,hb1,hbl,hbu⟩ := disjointDelta_bounds hn p.2 (abs_le.mpr hp.2)
  change 0 ≤ a at ha; change 0 ≤ b at hb
  change a ≤ 1/4 at ha1; change b ≤ 1/4 at hb1
  have hd : 0 ≤ d := mul_nonneg ht.1 (mul_nonneg ha hb)
  have hdab : d ≤ a*b := mul_le_of_le_one_left (mul_nonneg ha hb) ht.2
  have h := perturbed_disjoint_power hN hk (D:=D) (d:=d)
      (add_nonneg ha hb) (by dsimp [D];linarith) hd
      (by dsimp [D];nlinarith [sq_nonneg a,sq_nonneg b,mul_nonneg ha hb])
      (by dsimp [D];nlinarith [mul_nonneg ha (sub_nonneg.mpr hb1)])
  have hU : 0 ≤ U := mul_nonneg hN0.le (add_nonneg ha hb)
  have hUW : U ≤ W := by
    dsimp [U,D,W]
    rw [show (N:ℝ)/n*(p.1^2+p.2^2) = (N:ℝ)*(p.1^2/n+p.2^2/n) by ring]
    exact mul_le_mul_of_nonneg_left (add_le_add hau hbu) hN0.le
  have hWU : (4/π^2)*W ≤ U := by
    dsimp [U,D,W]
    rw [show (4/π^2)*((N:ℝ)/n*(p.1^2+p.2^2)) =
      (N:ℝ)*(((4/π^2)*p.1^2)/n+((4/π^2)*p.2^2)/n) by ring]
    exact mul_le_mul_of_nonneg_left (add_le_add hal hbl) hN0.le
  change _ ≤ exp (-(1/(2*π^2))*W)/N*(2*W^2+4*W)
  apply h.trans
  change exp (-U/8)/N*(2*U^2+4*U) ≤ _
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · apply div_le_div_of_nonneg_right _ hN0.le
    apply exp_le_exp.mpr
    calc -U/8 ≤ -((4/π^2)*W)/8 := by linarith
         _ = _ := by ring
  · nlinarith [sq_le_sq' (by linarith : -W ≤ U) hUW]
#print axioms disjoint_power_compare
end
end BanicFourier

/-! ## CertificateLaw -/

namespace MultinomialLocalization.IntervalArithmetic

open ProbabilityTheory OMA.OccupancyAbsoluteMoment
open scoped NNReal

noncomputable def rationalRate (z q : ℕ) : ℝ≥0 := (z:ℝ≥0) / q

def massAt (u : ℤ) (z q : ℕ) : ℕ → Bounds := iterateMass (expBounds u z q) z q

/-- Every computed mass interval contains the singleton probability under
the actual Poisson measure at this rational parameter. -/
theorem massAt_sound {u : ℤ} {z q : ℕ} (hu : 0 < u) (hq : 0 < q) (hz : z ≤ 400*q) :
    ∀ k, encloses (massAt u z q k) u (mass (rationalRate z q) k) := by
  apply iterateMass_sound _ u z q hq
  · simpa [mass,poissonMeasure_real_singleton,rationalRate, neg_div] using expBounds_sound hu hq hz
  · intro k
    have h := recurrence (rationalRate z q) k
    simp [rationalRate] at h
    have hq' : (q:ℝ) ≠ 0 := by positivity
    dsimp [rationalRate]
    field_simp at h ⊢
    nlinarith only [h]

/-- The computed first-absolute-moment interval encloses the expected
absolute distance from any given integer under that same Poisson law. -/
theorem gAt_sound {u : ℤ} {z q : ℕ} (hu : 0 < u) (hq : 0 < q) (hz : z ≤ 400*q) (k : ℕ) :
    encloses (gBounds k z q u (sumBounds (massAt u z q) (k+1)) (massAt u z q k)) u
      (∫ x : ℕ, |(k:ℝ)-(x:ℝ)| ∂poissonMeasure (rationalRate z q)) := by
  rw [abs_integral]
  have h := massAt_sound hu hq hz
  have hk := gBounds_sound (k := k) (z := z) hq (sumBounds_sound (k+1) h) (h k)
  simpa [cumulative,rationalRate,mul_div_assoc] using hk

#print axioms massAt_sound
#print axioms gAt_sound
end MultinomialLocalization.IntervalArithmetic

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
