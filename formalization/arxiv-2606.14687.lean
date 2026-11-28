import OMAStatements.S_arxiv_2606_14687
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/-!
# Intermediate theorems on spiked eigenvector fluctuations

Hengzhi He with Codex. Working Lean formalization of the mathematical note
under `manuscripts/arxiv-2606.14687.pdf` on the fork's `notes/arxiv-2606.14687` branch.
The declarations below are intermediate results for the full conjecture.
Checked with Lean 4.33.1 and the formal-conjectures project at
9097e2f90e66d2f6244209cb1c07f7120d17ec53.
-/

section

/-!
Independent-entry Gaussian coefficient matrices for the two-bridge construction.
A loop and each ordered pair use independent standard normals. Edge weights are
symmetric, and each unordered off-diagonal variance is split across two normals.
-/
namespace SpikeCovariance

open Matrix
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def edge (i j : ι) (a : ℝ) : Matrix ι ι ℝ :=
  Matrix.single i j a + Matrix.single j i a

def frob (A B : Matrix ι ι ℝ) : ℝ := ∑ i, ∑ j, A i j * B i j

omit [Fintype ι] in
theorem edge_symmetric (i j : ι) (a : ℝ) : (edge i j a).IsSymm := by
  simp [Matrix.IsSymm, edge, add_comm]

omit [Fintype ι] in
theorem loop_symmetric (i : ι) (a : ℝ) : (Matrix.single i i a : Matrix ι ι ℝ).IsSymm := by
  simp [Matrix.IsSymm]

theorem single_pairing (i j : ι) (a : ℝ) (B : Matrix ι ι ℝ) :
    frob (Matrix.single i j a) B = a * B i j := by
  classical
  simp [frob, Matrix.single_apply, ite_and, ite_mul]

theorem edge_pairing (i j : ι) (a : ℝ) (B : Matrix ι ι ℝ) :
    frob (edge i j a) B = a * (B i j + B j i) := by
  unfold edge
  calc
    frob (Matrix.single i j a + Matrix.single j i a) B =
      frob (Matrix.single i j a) B + frob (Matrix.single j i a) B := by
        simp [frob, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
    _ = _ := by rw [single_pairing, single_pairing, mul_add]

theorem edge_square (i j : ι) (a : ℝ) (h : i = j → a = 0) :
    edge i j a * edge i j a =
      Matrix.single i i (a ^ 2) + Matrix.single j j (a ^ 2) := by
  by_cases e : i = j
  · subst j
    simp [h rfl, edge]
  · simp [edge, add_mul, mul_add, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne a j i j e a, Matrix.single_mul_single_of_ne a i j i (Ne.symm e) a, add_comm,
      pow_two]

/-- Each row has total variance one. The loop variance is s_i², and the
unordered edge {i,j} has variance 2*w_ij². -/
theorem isotropy (s : ι → ℝ) (w : ι → ι → ℝ)
    (hw : ∀ i, w i i = 0) (hsym : ∀ i j, w i j = w j i)
    (hr : ∀ i, s i ^ 2 + 2 * ∑ j, w i j ^ 2 = 1) :
    (∑ i, Matrix.single i i (s i) * Matrix.single i i (s i) : Matrix ι ι ℝ) +
      (∑ i, ∑ j, edge i j (w i j) * edge i j (w i j)) = 1 := by
  classical
  have he (i j : ι) := edge_square i j (w i j) (by rintro rfl; exact hw _)
  simp_rw [he, Matrix.single_mul_single_same]
  ext k l
  by_cases eq : k = l
  · subst l
    simp [Matrix.single_apply, Matrix.sum_apply, Finset.sum_add_distrib,
      eq_comm, ← pow_two]
    have hh := hr k
    have hc : (∑ i, w i k ^ 2) = ∑ j, w k j ^ 2 :=
      Finset.sum_congr rfl (fun j _ => by rw [hsym j k])
    linarith
  · simp [Matrix.sum_apply, Finset.sum_add_distrib, eq,
      show ∀ i, ¬ (i = k ∧ i = l) from fun i h => eq (h.1.symm.trans h.2)]

/-- When all loop variances are ≤h and all off-diagonal variances are ≤h,
the covariance operator of the vectorized noise is bounded by 2h. -/
theorem covariance_bound (s : ι → ℝ) (w : ι → ι → ℝ) (h : ℝ)
    (hw : ∀ i, w i i = 0)
    (hs : ∀ i, s i ^ 2 ≤ 2 * h) (he : ∀ i j, 2 * (w i j) ^ 2 ≤ h)
    (B : Matrix ι ι ℝ) :
    (∑ i, frob (Matrix.single i i (s i)) B ^ 2) +
      (∑ i, ∑ j, frob (edge i j (w i j)) B ^ 2) ≤
      2 * h * (∑ i, ∑ j, B i j ^ 2) := by
  classical
  simp_rw [single_pairing, edge_pairing]
  have hpt (i j : ι) :
      (w i j * (B i j + B j i)) ^ 2 ≤
        (if i = j then 0 else h * ((B i j) ^ 2 + (B j i) ^ 2)) := by
    by_cases hij : i = j
    · subst j
      simp [hw]
    · rw [if_neg hij, mul_pow]
      calc
        w i j ^ 2 * (B i j + B j i) ^ 2 ≤
          w i j ^ 2 * (2 * (B i j ^ 2 + B j i ^ 2)) :=
            mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (B i j - B j i)]) (sq_nonneg _)
        _ ≤ h * (B i j ^ 2 + B j i ^ 2) := by
          rw [← mul_assoc, mul_comm (_ ^ 2) 2]
          exact mul_le_mul_of_nonneg_right (he i j) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hlo : (∑ i, (s i * B i i) ^ 2) ≤ ∑ i, 2 * h * (B i i) ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (hs i) (sq_nonneg _)
  let C (i j : ι) : ℝ := if i = j then 0 else h * B i j ^ 2
  have hup (i j : ι) : (w i j * (B i j + B j i)) ^ 2 ≤ C i j + C j i := by
    calc
      _ ≤ _ := hpt i j
      _ = _ := by by_cases e : i = j <;> simp [C, e, Ne.symm, mul_add]
  have htotal := add_le_add hlo (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => hup i j)))
  have hswap : (∑ i, ∑ j, C j i) = ∑ i, ∑ j, C i j := Finset.sum_comm
  simp_rw [Finset.sum_add_distrib] at htotal
  rw [hswap] at htotal
  have row (i : ι) : h * (B i i) ^ 2 + (∑ j, C i j) = ∑ j, h * (B i j) ^ 2 := by
    calc
      _ = (∑ j, if i = j then h * B i j ^ 2 else 0) + ∑ j, C i j := by simp
      _ = _ := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        by_cases e : i = j <;> simp [C, e]
  have total : (∑ i, h * B i i ^ 2) + (∑ i, ∑ j, C i j) =
      (∑ i, ∑ j, h * B i j ^ 2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => row i
  calc
    _ ≤ _ := htotal
    _ = 2 * h * (∑ i, ∑ j, B i j ^ 2) := by
      have hdiag : (∑ i, 2 * h * B i i ^ 2) = 2 * ∑ i, h * B i i ^ 2 := by
        simp only [mul_assoc, Finset.mul_sum]
      have hall : h * (∑ i, ∑ j, B i j ^ 2) = ∑ i, ∑ j, h * B i j ^ 2 := by
        simp only [Finset.mul_sum]
      rw [hdiag, mul_assoc, hall, ← total]
      ring


/-- The trace identity for the normalized diagonal eigenmatrix of Definition 7.8:
sum its equation after undoing the two Z factors and use the column sums of P. -/
theorem fixed_point_trace (P : ι → ι → ℝ) (z s : ι → ℝ)
    (hz : ∀ i, z i ≠ 0) (hcols : ∀ j, ∑ i, P i j = 1)
    (hf : ∀ i, s i = z i ^ 2 * ∑ j, P i j * s j) :
    (∑ i, s i / z i ^ 2) = ∑ j, s j := by
  have hdiv (i : ι) : s i / z i ^ 2 = ∑ j, P i j * s j := by
    apply (div_eq_iff (pow_ne_zero 2 (hz i))).2
    rw [hf i, mul_comm]
  rw [Finset.sum_congr rfl (fun i _ => hdiv i), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul, hcols, one_mul]

/-- The normalization along the signal can be bounded without using a random
matrix limit, once trace is taken in the fixed-point equation. -/
theorem certificate_signal_mass {s t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u)
    (htr : u + t * (1 - s) = 1) : 1 - 1 / t ≤ s := by
  have h : 1 - s ≤ 1 / t := (le_div_iff₀ ht).2 (by nlinarith)
  linarith

/-- Positivity propagates along a path through the diagonal covariance map.
For bridges of variance d^(-1/2), this yields the 1/d scale at the third site. -/
theorem two_edge_mass (P : ι → ι → ℝ) (z s : ι → ℝ) (a b c : ι)
    (hP : ∀ i j, 0 ≤ P i j) (hs : ∀ j, 0 ≤ s j)
    (hf : ∀ i, s i = z i ^ 2 * ∑ j, P i j * s j) :
    z c ^ 2 * P c b * (z b ^ 2 * P b a * s a) ≤ s c := by
  have hstep (i j : ι) : z i ^ 2 * P i j * s j ≤ s i := by
    have hin : P i j * s j ≤ ∑ k, P i k * s k :=
      Finset.single_le_sum (fun k _ => mul_nonneg (hP i k) (hs k)) (Finset.mem_univ j)
    calc _ = z i ^ 2 * (P i j * s j) := mul_assoc _ _ _
         _ ≤ z i ^ 2 * (∑ k, P i k * s k) := mul_le_mul_of_nonneg_left hin (sq_nonneg _)
         _ = s i := (hf i).symm
  exact (mul_le_mul_of_nonneg_left (hstep b a) (mul_nonneg (sq_nonneg _) (hP c b))).trans (hstep c b)

end SpikeCovariance

end

section

/-!
Trace-one fixed points of positivity-improving maps on finite complex matrices.
A compact Rayleigh quotient argument constructs a singular positive semidefinite
difference. The argument needs real linearity, so it also applies to real-linear
maps on the ambient complex matrices.
-/
namespace SpikeUnique

open Matrix
open scoped BigOperators ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private def quadratic (S : Matrix ι ι ℂ) (x : ι → ℂ) : ℝ :=
  (star x ⬝ᵥ S.mulVec x).re

omit [DecidableEq ι] [Nonempty ι] in
private theorem quadratic_continuous (S : Matrix ι ι ℂ) : Continuous (quadratic S) := by
  unfold quadratic Matrix.mulVec dotProduct
  simp only [Pi.star_apply]
  fun_prop

omit [DecidableEq ι] [Nonempty ι] in
private theorem quadratic_smul (S : Matrix ι ι ℂ) (r : ℝ) (x : ι → ℂ) :
    quadratic S (r • x) = r ^ 2 * quadratic S x := by
  simp [quadratic, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    pow_two, mul_assoc]

omit [DecidableEq ι] [Nonempty ι] in
private theorem quadratic_difference (S T : Matrix ι ι ℂ) (r : ℝ) (x : ι → ℂ) :
    quadratic (S - r • T) x = quadratic S x - r * quadratic T x := by
  simp [quadratic, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul]

/-- A nonzero positive semidefinite matrix is sent to a positive definite
matrix. Thus any two positive semidefinite trace-one fixed points coincide. -/
theorem unique_trace_one_fixed (L : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ)
    (hL : ∀ M : Matrix ι ι ℂ, M.PosSemidef → M ≠ 0 → (L M).PosDef)
    {S T : Matrix ι ι ℂ} (hS : S.PosSemidef) (hT : T.PosSemidef)
    (hs : S.trace = 1) (ht : T.trace = 1) (hfs : L S = S) (hft : L T = T) :
    S = T := by
  classical
  have hTne : T ≠ 0 := by intro e; rw [e, Matrix.trace_zero] at ht; exact zero_ne_one ht
  have hPd : T.PosDef := hft ▸ hL T hT hTne
  let U : Set (ι → ℂ) := Metric.sphere 0 1
  have norm_of_mem {x : ι → ℂ} (hx : x ∈ U) : ‖x‖ = 1 := by simpa [U] using hx
  have ne_of_mem {x : ι → ℂ} (hx : x ∈ U) : x ≠ 0 := by
    intro e
    simpa [e] using norm_of_mem hx
  let ratio (x : ι → ℂ) : ℝ := quadratic S x / quadratic T x
  have hpos (x : ι → ℂ) (hx : x ≠ 0) : 0 < quadratic T x :=
    hPd.re_dotProduct_pos hx
  have hcont : ContinuousOn ratio U :=
    (quadratic_continuous S).continuousOn.div (quadratic_continuous T).continuousOn
      (fun x hx => (hpos x (ne_of_mem hx)).ne')
  have hne : U.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : ι → ℂ) 1).exists_isMinOn hne hcont
  let t := ratio u
  have hmin' (x : ι → ℂ) (hx : x ≠ 0) : t ≤ ratio x := by
    let r : ℝ := ‖x‖⁻¹
    have hr : r ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hx)
    have hy : r • x ∈ U := by
      simpa [U, Metric.mem_sphere, dist_zero_right, r] using
        (norm_smul_inv_norm (𝕜 := ℝ) hx)
    have heqr : ratio (r • x) = ratio x := by
      unfold ratio
      rw [quadratic_smul, quadratic_smul]
      exact mul_div_mul_left _ _ (pow_ne_zero 2 hr)
    exact heqr ▸ hmin hy
  let D := S - t • T
  have hdform (x : ι → ℂ) : 0 ≤ quadratic D x := by
    by_cases e : x = 0
    · simp [e, quadratic]
    · have h := (le_div_iff₀ (hpos x e)).mp (hmin' x e)
      rw [quadratic_difference]
      exact sub_nonneg.mpr h
  have hD : D.PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (hS.isHermitian.sub (hT.isHermitian.smul (show IsSelfAdjoint t from by rfl)))
    intro x
    refine Complex.nonneg_iff.mpr ⟨hdform x, ?_⟩
    obtain ⟨_, hsim⟩ := Complex.nonneg_iff.mp (hS.dotProduct_mulVec_nonneg x)
    obtain ⟨_, htim⟩ := Complex.nonneg_iff.mp (hT.dotProduct_mulVec_nonneg x)
    simp [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      ← hsim, ← htim]
  have hzero : quadratic D u = 0 := by
    rw [quadratic_difference]
    dsimp [t, ratio]
    rw [div_mul_cancel₀ _ (hpos u (ne_of_mem hu)).ne', sub_self]
  have hDf : L D = D := by simp [D, hfs, hft]
  have hz : D = 0 := by
    by_contra hn
    have hp : D.PosDef := hDf ▸ hL D hD hn
    exact (hp.re_dotProduct_pos (ne_of_mem hu)).ne' hzero
  have heq : S = t • T := sub_eq_zero.mp hz
  have htrace := congrArg Matrix.trace heq
  rw [hs, Matrix.trace_smul, ht] at htrace
  have hone : 1 = t := by
    simpa [Complex.smul_re] using congrArg Complex.re htrace
  simpa [← hone] using heq


/-- The full-GOE covariance summand is positivity improving even when added to
an arbitrary positive map and scaled by any positive variance. -/
theorem goe_smoothing {S U : Matrix ι ι ℂ} (hS : S.PosSemidef) (hne : S ≠ 0)
    (hU : U.PosSemidef) {c : ℝ} (hc : 0 < c) :
    (U + c • (S.trace.re • (1 : Matrix ι ι ℂ) + S.transpose)).PosDef := by
  have htrace_ne : S.trace ≠ 0 := fun heq => hne (hS.trace_eq_zero_iff.mp heq)
  have htrace_pos : 0 < S.trace := lt_of_le_of_ne hS.trace_nonneg (Ne.symm htrace_ne)
  have hreal : 0 < S.trace.re := (Complex.pos_iff.mp htrace_pos).1
  have hfirst : (S.trace.re • (1 : Matrix ι ι ℂ)).PosDef :=
    Matrix.PosDef.one.smul hreal
  exact ((hfirst.add_posSemidef hS.transpose).smul hc).posSemidef_add hU

/-- The positive Z conjugation appearing in the KKT fixed-point equation
preserves positivity improvement. -/
theorem goe_smoothing_congruence {S U Z : Matrix ι ι ℂ} (hS : S.PosSemidef)
    (hne : S ≠ 0) (hU : U.PosSemidef) (hZ : Z.PosDef) {c : ℝ} (hc : 0 < c) :
    (Z * (U + c • (S.trace.re • (1 : Matrix ι ι ℂ) + S.transpose)) * Z).PosDef := by
  have result := (goe_smoothing hS hne hU hc).conjTranspose_mul_mul_same
    (B := Z) (Matrix.mulVec_injective_of_isUnit hZ.isUnit)
  simpa [hZ.isHermitian.eq] using result

/-- Uniqueness for the smoothed KKT map, assuming the explicit covariance
formula and the KKT fixed-point identity for the two candidate optimizers. -/
theorem unique_smoothed_fixed (L : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ)
    (U : Matrix ι ι ℂ → Matrix ι ι ℂ) {Z : Matrix ι ι ℂ} (hZ : Z.PosDef)
    {c : ℝ} (hc : 0 < c) (hU : ∀ S, S.PosSemidef → (U S).PosSemidef)
    (hformula : ∀ S, S.PosSemidef →
      L S = Z * (U S + c • (S.trace.re • (1 : Matrix ι ι ℂ) + S.transpose)) * Z)
    {S T : Matrix ι ι ℂ} (hS : S.PosSemidef) (hT : T.PosSemidef)
    (hs : S.trace = 1) (ht : T.trace = 1) (hfs : L S = S) (hft : L T = T) :
    S = T := by
  apply unique_trace_one_fixed L _ hS hT hs ht hfs hft
  intro M hM hn
  rw [hformula M hM]
  exact goe_smoothing_congruence hM hn (hU M hM) hZ hc

end SpikeUnique

end

section

namespace SpikeGOE
open Matrix
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coefficients of a full real GOE, embedded in complex matrices. Summing over
all *ordered* pairs makes the diagonal variance exactly twice the off-diagonal
variance. A common scalar rescaling gives any desired noise level. -/
def goeEdge (i j : ι) : Matrix ι ι ℂ :=
  Matrix.single i j 1 + Matrix.single j i 1

private theorem goe_sandwich_expansion (i j : ι) (S : Matrix ι ι ℂ) :
    goeEdge i j * S * goeEdge i j =
      (Matrix.single i j (S j i) + Matrix.single i i (S j j)) +
      (Matrix.single j i (S i j) + Matrix.single j j (S i i)) := by
  simp [goeEdge, add_mul, mul_add, Matrix.single_mul_mul_single, add_assoc, add_comm, add_left_comm]

/-- The full GOE covariance formula, for any complex test matrix. -/
theorem goe_covariance_formula (S : Matrix ι ι ℂ) :
    (∑ i, ∑ j, goeEdge i j * S * goeEdge i j) =
      (2 : ℂ) • (S.transpose + Matrix.diagonal (fun _ : ι => S.trace)) := by
  classical
  simp_rw [goe_sandwich_expansion]
  ext a b
  by_cases e : a = b
  · subst b
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and, Finset.sum_add_distrib,
      Matrix.trace, Matrix.diag_apply, Matrix.smul_apply, Matrix.transpose_apply]
    ring
  · have hd (i : ι) : ¬ (i = a ∧ i = b) := fun h => e (h.1.symm.trans h.2)
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and, Finset.sum_add_distrib,
      Matrix.smul_apply, Matrix.transpose_apply, e, hd]
    ring

end SpikeGOE

end

section

/-!
Exact two-bridge eigenvector transfer for the Kunisky counterexample.
The scalar equations arise by taking the two marked coordinates of the
resolvent block equations. This file does not assume the conjecture.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace SpikeTransfer

/-- Extract the marked coordinate from a solved block equation. The forcing is
supported at that one vertex. The inverse only has to be a left inverse. -/
theorem marked_coordinate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L Q : Matrix ι ι ℝ) (j : ι) (u : ι → ℝ) (f : ℝ)
    (hQL : Q * L = 1) (hu : L.mulVec u = Pi.single j f) :
    u j = Q j j * f := by
  have h := congrArg (fun w : ι → ℝ => (Q.mulVec w) j) hu
  rw [Matrix.mulVec_mulVec, hQL, Matrix.one_mulVec, Matrix.mulVec_single] at h
  exact h

theorem twoBridge_needing_no_division {ε g h qb qc a b c : ℝ}
    (hb : b = qb * (ε * g * a + ε * h * c)) (hc : c = qc * ε * h * b) :
    (1 - ε ^ 2 * h ^ 2 * qb * qc) * c = ε ^ 2 * g * h * qb * qc * a := by
  linear_combination hc + (qc * ε * h) * hb

theorem twoBridge_scaled {ε g h qb qc a b c s : ℝ}
    (hb : b = qb * (ε * g * a + ε * h * c)) (hc : c = qc * ε * h * b)
    (hscale : s * ε ^ 2 = 1) (hd : 1 - ε ^ 2 * h ^ 2 * qb * qc ≠ 0) :
    s * c = g * h * qb * qc * a / (1 - ε ^ 2 * h ^ 2 * qb * qc) := by
  apply (eq_div_iff hd).2
  calc s * c * (1 - ε ^ 2 * h ^ 2 * qb * qc)
      = s * ((1 - ε ^ 2 * h ^ 2 * qb * qc) * c) := by ring
    _ = _ := by 
      rw [twoBridge_needing_no_division hb hc]
      linear_combination g * h * qb * qc * a * hscale

/-- Sequential continuity at the limiting diagonal resolvent values.
In particular this applies pathwise along any a.s.-convergent subsequence. -/
theorem twoBridge_limit
    (ε g h qb qc a b c s : ℕ → ℝ) (G H : ℝ)
    (hb : ∀ n, b n = qb n * (ε n * g n * a n + ε n * h n * c n))
    (hc : ∀ n, c n = qc n * ε n * h n * b n)
    (hscale : ∀ n, s n * ε n ^ 2 = 1)
    (hε : Tendsto ε atTop (𝓝 0)) (hg : Tendsto g atTop (𝓝 G))
    (hh : Tendsto h atTop (𝓝 H)) (hqb : Tendsto qb atTop (𝓝 (1/2)))
    (hqc : Tendsto qc atTop (𝓝 (1/2))) (ha : Tendsto a atTop (𝓝 (Real.sqrt 3 / 2))) :
    Tendsto (fun n => s n * c n) atTop (𝓝 (Real.sqrt 3 / 8 * G * H)) := by
  have hden : Tendsto (fun n => 1 - ε n ^ 2 * h n ^ 2 * qb n * qc n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((((hε.pow 2).mul (hh.pow 2)).mul hqb).mul hqc)
  have heq : (fun n => s n * c n) =ᶠ[atTop]
      (fun n => g n * h n * qb n * qc n * a n /
                 (1 - ε n ^ 2 * h n ^ 2 * qb n * qc n)) := by
    filter_upwards [hden.eventually_ne (by norm_num : (1 : ℝ) ≠ 0)] with n hn
    exact twoBridge_scaled (hb n) (hc n) (hscale n) hn
  apply Tendsto.congr' heq.symm
  change Tendsto ((g * h * qb * qc * a) /
      (fun n => 1 - ε n ^ 2 * h n ^ 2 * qb n * qc n)) atTop _
  have ht := ((((hg.mul hh).mul hqb).mul hqc).mul ha).div hden (by norm_num)
  rwa [show G * H * (1/2) * (1/2) * (Real.sqrt 3 / 2) / 1 =
        Real.sqrt 3 / 8 * G * H by ring] at ht

theorem gaussianSquareLaplace (t : ℝ) :
    (∫ x : ℝ, Real.exp (-(t*x)^2 / 2) ∂gaussianReal 0 1)
      = (Real.sqrt (1+t^2))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0)]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  have f (x : ℝ) : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x^2 / 2) *
      Real.exp (-(t*x)^2 / 2) = (Real.sqrt (2*Real.pi))⁻¹ *
      Real.exp (-((1+t^2)/2) * x^2) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [f]
  rw [integral_const_mul, integral_gaussian]
  have hpos : 0 < (1 + t^2 : ℝ) := by positivity
  rw [show Real.pi / ((1+t^2)/2) = (2*Real.pi)/(1+t^2) by field_simp]
  rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hpi : 0 < Real.sqrt (2 * Real.pi) := by positivity
  field_simp

/-- The characteristic function of a product of two independent standard normals. -/
theorem gaussianProduct_char (t : ℝ) :
    (∫ z : ℝ × ℝ, Complex.exp (((t * z.1 * z.2 : ℝ) : ℂ) * Complex.I)
       ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) =
      (((Real.sqrt (1+t^2))⁻¹ : ℝ) : ℂ) := by
  have hf : Integrable
      (fun z : ℝ × ℝ => Complex.exp (((t * z.1 * z.2 : ℝ) : ℂ) * Complex.I))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
    exact ae_of_all _ (fun z => le_of_eq (Complex.norm_exp_ofReal_mul_I _))
  rw [integral_prod _ hf]
  have inner (x : ℝ) :
      (∫ y : ℝ, Complex.exp (((t * x * y : ℝ) : ℂ) * Complex.I) ∂gaussianReal 0 1) =
          ((Real.exp (-(t*x)^2/2) : ℝ) : ℂ) := by
    have u := charFun_gaussianReal (μ := 0) (v := 1) (t * x)
    rw [charFun_apply_real] at u
    simp only [Complex.ofReal_mul] at u ⊢
    rw [u, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  simp_rw [inner]
  rw [integral_complex_ofReal, gaussianSquareLaplace]


end SpikeTransfer

end

section

open MeasureTheory ProbabilityTheory

namespace SpikeTransfer

/-- For every possible deterministic subsequential normalization, the product of
two Gaussian random variables fails the standard normal characteristic function.
It suffices to compare its values at frequencies one and two. -/
theorem productChar_separates_all_scales (k : ℝ) :
    ¬ ∀ t : ℝ, (Real.sqrt (1 + (k*t)^2))⁻¹ = Real.exp (-t^2/2) := by
  intro H
  have h1 := H 1
  have h2 := H 2
  norm_num at h1 h2
  have hExp : Real.exp (-2 : ℝ) = (Real.exp (-(1/2) : ℝ)) ^ 4 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  have hrel : (Real.sqrt (1 + (k*2)^2))⁻¹ =
      ((Real.sqrt (1+k^2))⁻¹)^4 := by
    calc
      _ = Real.exp (-2) := h2
      _ = _ := by rw [hExp, h1]
  rw [inv_pow] at hrel
  have hrad := inv_injective hrel
  have hu_sq := Real.sq_sqrt (show 0 ≤ 1+k^2 by positivity)
  have hv_sq := Real.sq_sqrt (show 0 ≤ 1+(k*2)^2 by positivity)
  have hp : 1 + (k * 2)^2 = (1+k^2)^4 := by
    calc _ = (Real.sqrt (1+(k*2)^2))^2 := hv_sq.symm
         _ = ((Real.sqrt (1+k^2))^2)^4 := by rw [hrad]; ring
         _ = _ := by rw [hu_sq]
  by_cases hk : k = 0
  · subst k
    norm_num at h1
    have ht := Real.exp_lt_one_iff.mpr (show (-(1/2) : ℝ) < 0 by norm_num)
    linarith
  · have h4 : 0 < k ^ 4 := by positivity
    have h6 : 0 ≤ k ^ 6 := by positivity
    have h8 : 0 ≤ k ^ 8 := by positivity
    nlinarith [hp]

theorem productLaw_CF_differs_from_std (k : ℝ) :
    ¬ ∀ t : ℝ, (∫ z : ℝ × ℝ, Complex.exp ((((k*t) * z.1 * z.2 : ℝ) : ℂ) * Complex.I)
       ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) = ((Real.exp (-t^2/2) : ℝ) : ℂ) := by
  intro H
  apply productChar_separates_all_scales k
  intro t
  exact Complex.ofReal_injective ((gaussianProduct_char (k*t)).symm.trans (H t))


end SpikeTransfer

end

section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace SpikeObstruction

local notation "γ" => gaussianReal 0 1

private noncomputable def e (x : ℝ) := Real.exp (x ^ 2 / 2)

private theorem de (x : ℝ) : HasDerivAt e (x * e x) x := by
  unfold e
  convert ((((hasDerivAt_id x).pow 2).div_const 2).exp) using 1 <;> first | rfl | (try dsimp; ring)

private theorem d1 : deriv e = fun x : ℝ => x * e x := by
  funext x
  exact (de x).deriv

private theorem d2 : deriv (fun x : ℝ => x * e x) =
    fun x => (1 + x ^ 2) * e x := by
  funext x
  convert ((hasDerivAt_id x).mul (de x)).deriv using 1 <;> first | rfl | (try dsimp; ring)

private theorem d3 : deriv (fun x : ℝ => (1 + x ^ 2) * e x) =
    fun x => (3 * x + x ^ 3) * e x := by
  funext x
  convert (((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).pow 2)).mul
    (de x)).deriv using 1 <;> first | rfl | (try dsimp; ring)

private theorem d4 : deriv (fun x : ℝ => (3 * x + x ^ 3) * e x) 0 = 3 := by
  convert ((((hasDerivAt_const (0 : ℝ) (3 : ℝ)).mul (hasDerivAt_id 0)).add
    ((hasDerivAt_id (0 : ℝ)).pow 3)).mul (de 0)).deriv using 1 <;> first | rfl | norm_num [e]

theorem standardGaussian_fourthMoment : (∫ x : ℝ, x ^ 4 ∂γ) = 3 := by
  calc
    _ = iteratedDeriv 4 (mgf (fun x : ℝ => x) γ) 0 := by
      rw [iteratedDeriv_mgf_zero] <;> simp
    _ = iteratedDeriv 4 e 0 := by
      rw [mgf_fun_id_gaussianReal]
      simp only [zero_mul, zero_add, NNReal.coe_one, one_mul]
      rfl
    _ = 3 := by
      change iteratedDeriv (3+1) e 0 = 3
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
          d1, d2, d3, d4]


/-- The pushforward of two independent standard normals by their product. -/
noncomputable def productLaw : Measure ℝ :=
  (Measure.prod γ γ).map (fun z : ℝ × ℝ => z.1 * z.2)

private theorem productMoment (n : ℕ) :
    (∫ x : ℝ, x ^ n ∂productLaw) = (∫ x : ℝ, x ^ n ∂γ) ^ 2 := by
  unfold productLaw
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_pow]
  exact (integral_prod_mul (μ := γ) (ν := γ) (fun x : ℝ => x^n)
    (fun x : ℝ => x^n)).trans (sq _).symm

theorem product_fourthMoment : (∫ x : ℝ, x ^ 4 ∂productLaw) = 9 := by
  rw [productMoment, standardGaussian_fourthMoment]
  norm_num

private theorem centeredGaussian_secondMoment (v : ℝ≥0) :
    (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v) = (v : ℝ) := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa only [integral_id_gaussianReal, sub_zero] using h

/-- The product distribution is different from every Gaussian law, including degenerate laws. -/
theorem productLaw_ne_gaussian (m : ℝ) (v : ℝ≥0) :
    productLaw ≠ gaussianReal m v := by
  intro h
  have hm := productMoment 1
  rw [h] at hm
  simp at hm
  subst m
  have hv := productMoment 2
  rw [h, centeredGaussian_secondMoment, centeredGaussian_secondMoment] at hv
  have hv1 : v = 1 := by
    apply NNReal.coe_injective
    simpa using hv
  subst v
  have hf := product_fourthMoment
  rw [h, standardGaussian_fourthMoment] at hf
  norm_num at hf

/-- Any two independent real standard Gaussian random variables have a non-Gaussian product. -/
theorem independentStandardGaussian_product_ne_gaussian {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hx : Measurable X) (hy : Measurable Y) (hi : IndepFun X Y P)
    (hX : P.map X = γ) (hY : P.map Y = γ) (m : ℝ) (v : ℝ≥0) :
    P.map (fun w => X w * Y w) ≠ gaussianReal m v := by
  have hj := hi.map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable
  rw [hX, hY] at hj
  have heq : P.map (fun w => X w * Y w) = productLaw := by
    unfold productLaw
    rw [← hj, Measure.map_map (by fun_prop) (hx.prodMk hy)]
    rfl
  rw [heq]
  exact productLaw_ne_gaussian m v

/-- No scalar multiple of the product of two independent standard Gaussians has
standard Gaussian law. The zero scalar is included. -/
theorem scaledProduct_ne_standard {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hx : Measurable X) (hy : Measurable Y) (hi : IndepFun X Y P)
    (hX : P.map X = γ) (hY : P.map Y = γ) (t : ℝ) :
    P.map (fun w => t * (X w * Y w)) ≠ γ := by
  intro h
  by_cases ht : t = 0
  · subst t
    simp only [zero_mul, Measure.map_const, measure_univ, one_smul] at h
    rw [← gaussianReal_zero_var 0] at h
    exact zero_ne_one (gaussianReal_ext_iff.mp h).2
  · have hback := congrArg (fun ν : Measure ℝ => ν.map (t⁻¹ * ·)) h
    change (P.map (fun w => t * (X w * Y w))).map (t⁻¹ * ·) =
        (gaussianReal 0 1).map (t⁻¹ * ·) at hback
    rw [Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul] at hback
    have hfun : (fun x : ℝ => t⁻¹ * x) ∘ (fun w => t * (X w * Y w)) =
        fun w => X w * Y w := by
      funext w
      simp [Function.comp_apply, ← mul_assoc, ht]
    rw [hfun] at hback
    exact independentStandardGaussian_product_ne_gaussian P hx hy hi hX hY _ _ hback

/-- A sequence with a subsequential scaled-normal-product limit cannot converge
in distribution to a standard Gaussian. The input variables may live on
different probability spaces for every index. -/
theorem subsequence_scaledProduct_excludes_gaussian_limit
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hx : Measurable X) (hy : Measurable Y) (hi : IndepFun X Y P)
    (hX : P.map X = γ) (hY : P.map Y = γ)
    {Ωn : ℕ → Type*} [m : ∀ n, MeasurableSpace (Ωn n)]
    (μ : (n : ℕ) → Measure (Ωn n)) [∀ n, IsProbabilityMeasure (μ n)]
    (Z : (n : ℕ) → Ωn n → ℝ) (φ : ℕ → ℕ)
    (hφ : Filter.Tendsto φ Filter.atTop Filter.atTop) (t : ℝ)
    (hlim : TendstoInDistribution (fun n => Z (φ n)) Filter.atTop
      (fun w => t * (X w * Y w)) (fun n => μ (φ n)) P) :
    ¬ TendstoInDistribution Z Filter.atTop id μ γ := by
  intro hz
  have hsub : TendstoInDistribution (fun n => Z (φ n)) Filter.atTop
      id (fun n => μ (φ n)) γ := {
    forall_aemeasurable := fun n => hz.forall_aemeasurable (φ n)
    aemeasurable_limit := hz.aemeasurable_limit
    tendsto := hz.tendsto.comp hφ }
  have heq := tendstoInDistribution_unique (fun n => Z (φ n)) hlim hsub
  rw [Measure.map_id] at heq
  exact scaledProduct_ne_standard P hx hy hi hX hY t heq

end SpikeObstruction

end

/-!
Realification of Hermitian noise gives an exactly vanishing eigenvector
coordinate. The proof uses the skew-symmetric matrix representing
multiplication by i, and applies to every realization.
-/
namespace SpikePhase
open Matrix

variable {ι : Type*} [Fintype ι]

theorem skew_quadratic (J : Matrix ι ι ℝ) (hJ : J.transpose = -J)
    (u : ι → ℝ) : u ⬝ᵥ J.mulVec u = 0 := by
  have h := Matrix.dotProduct_transpose_mulVec J u u
  rw [hJ, Matrix.neg_mulVec, dotProduct_neg] at h
  linarith

/-- Any eigenvector of the spiked matrix with nonzero signal overlap is
orthogonal to the phase direction Jv. No spectral gap is required. -/
theorem phase_coordinate_zero (J W : Matrix ι ι ℝ) (hJ : J.transpose = -J)
    (hW : W.transpose = W) (hJW : J * W = W * J)
    {θ eig : ℝ} (hθ : θ ≠ 0) (v w : ι → ℝ) (hov : v ⬝ᵥ w ≠ 0)
    (he : (θ • Matrix.vecMulVec v v + W).mulVec w = eig • w) :
    w ⬝ᵥ J.mulVec v = 0 := by
  have hJWskew : (J*W).transpose = -(J*W) := by
    rw [Matrix.transpose_mul, hJ, hW, Matrix.mul_neg, hJW]
  have hq := skew_quadratic (J*W) hJWskew w
  have hq' := skew_quadratic J hJ w
  have hact : (Matrix.vecMulVec v v).mulVec w = (v ⬝ᵥ w) • v := by
    ext i
    simp [Matrix.vecMulVec, Matrix.mulVec, dotProduct, Finset.mul_sum,
      mul_comm, mul_left_comm]
  have hb := congrArg (fun x => w ⬝ᵥ (J.mulVec x)) he
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, hact, Matrix.mulVec_add,
    Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_smul, hq, add_zero, Matrix.mulVec_smul,
    dotProduct_smul, hq', smul_zero] at hb
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left hθ)).resolve_left hov

variable [DecidableEq ι]

noncomputable def phase : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks 0 (-1) 1 0

noncomputable def realBlock (A B : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks A (-B) B A

omit [Fintype ι] in
theorem phase_skew : (phase (ι := ι)).transpose = -(phase (ι := ι)) := by
  ext i j
  cases i <;> cases j <;> simp [phase, Matrix.transpose_apply, Matrix.one_apply, eq_comm]

omit [Fintype ι] [DecidableEq ι] in
theorem block_symmetric (A B : Matrix ι ι ℝ) (hA : A.transpose = A)
    (hB : B.transpose = -B) : (realBlock A B).transpose = realBlock A B := by
  simp [realBlock, Matrix.fromBlocks_transpose, hA, hB]

theorem block_commutes (A B : Matrix ι ι ℝ) :
    phase * realBlock A B = realBlock A B * phase := by
  simp [phase, realBlock, Matrix.fromBlocks_multiply]

theorem realBlock_phase_zero (A B : Matrix ι ι ℝ) (hA : A.transpose = A)
    (hB : B.transpose = -B) {θ eig : ℝ} (hθ : θ ≠ 0) (v w : ι ⊕ ι → ℝ)
    (hov : v ⬝ᵥ w ≠ 0)
    (he : (θ • Matrix.vecMulVec v v + realBlock A B).mulVec w = eig • w) :
    w ⬝ᵥ (phase.mulVec v) = 0 :=
  phase_coordinate_zero phase (realBlock A B) phase_skew (block_symmetric A B hA hB)
    (block_commutes A B) hθ v w hov he

end SpikePhase

/-!
The variance transition matrix of the realification of normalized complex GUE
has weights 2/d on the diagonal, zero on the paired phase coordinate and 1/d
elsewhere. Two transitions spread mass to every direction.
-/
namespace SpikePhase
open Finset
variable {ι : Type*} [Fintype ι]

noncomputable def transition (e : ι ≃ ι) (s : ι → ℝ) (i : ι) : ℝ :=
  ((∑ j, s j) + s i - s (e i)) / (Fintype.card ι : ℝ)

theorem transition_nonneg (e : ι ≃ ι) {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) (i : ι) :
    0 ≤ transition e s i := by
  have h : s (e i) ≤ ∑ j, s j := single_le_sum (fun j _ => hs j) (mem_univ _)
  exact div_nonneg (by linarith [hs i]) (Nat.cast_nonneg _)

theorem transition_mono (e : ι ≃ ι) {s t : ι → ℝ} (hst : ∀ i, s i ≤ t i) (i : ι) :
    transition e s i ≤ transition e t i := by
  have hh := transition_nonneg e (s := fun j => t j - s j) (fun j => sub_nonneg.mpr (hst j)) i
  unfold transition at *
  rw [Finset.sum_sub_distrib] at hh
  linarith only [show 0 ≤
    (((∑ j, t j) + t i - t (e i)) / (Fintype.card ι : ℝ) -
    ((∑ j, s j) + s i - s (e i)) / (Fintype.card ι : ℝ)) by
      convert hh using 1; ring]

theorem transition_smul (e : ι ≃ ι) (c : ℝ) (s : ι → ℝ) (i : ι) :
    transition e (fun j => c*s j) i = c * transition e s i := by
  simp only [transition, ← Finset.mul_sum]
  ring

theorem transition_sum [Nonempty ι] (e : ι ≃ ι) (s : ι → ℝ) :
    ∑ i, transition e s i = ∑ i, s i := by
  simp only [transition, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, e.sum_comp]
  field_simp
  ring

theorem variance_lower [Nonempty ι] (e : ι ≃ ι) (he : ∀ i, e (e i) = i)
    (hd : 4 ≤ Fintype.card ι) (s z : ι → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hsum : ∑ i, s i = 1) (c : ℝ) (hc : 0 ≤ c) (hz : ∀ i, c ≤ z i)
    (hfix : ∀ i, s i = (z i)^2 * transition e s i) (i : ι) :
    c^4 / 2 ≤ (Fintype.card ι : ℝ) * s i := by
  let d : ℝ := Fintype.card ι
  have hd' : 4 ≤ d := by dsimp [d]; exact_mod_cast hd
  have hdpos : 0 < d := by linarith
  have hstep j : c^2 * transition e s j ≤ s j := by
    rw [hfix j]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc (hz j) 2) (transition_nonneg e hs _)
  have htwo : c^4 * transition e (transition e s) i ≤ s i := by
    have hm := transition_mono e hstep i
    rw [transition_smul] at hm
    calc _ = c^2 * (c^2 * transition e (transition e s) i) := by ring
         _ ≤ _ := (mul_le_mul_of_nonneg_left hm (sq_nonneg c)).trans (hstep i)
  have hu : s (e i) ≤ 1 := hsum ▸ single_le_sum (fun j _ => hs j) (mem_univ (e i))
  have h : 1 / (2*d) ≤ transition e (transition e s) i := by
    unfold transition
    rw [show (∑ j, ((∑ k, s k) + s j - s (e j)) / (Fintype.card ι : ℝ)) = ∑ j, s j
      from transition_sum e s, hsum, he]
    change 1 / (2*d) ≤ (1 + (1 + s i - s (e i))/d - (1 + s (e i)-s i)/d)/d
    field_simp
    nlinarith [hs i]
  have endbound := (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ c^4)).trans htwo
  have h' : c^4 / (2*d) ≤ s i := by simpa only [div_eq_mul_inv, one_mul] using endbound
  rw [div_le_iff₀ (by positivity)] at h'
  change c^4 / 2 ≤ d * s i
  linarith

end SpikePhase

/-!
A diagonal certificate for a complex block semidefinite constraint, including
the equality case. The competitors can have arbitrary complex entries.
-/
namespace SpikePhase
open Matrix
open scoped ComplexOrder
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [Fintype ι] in
theorem gram_diagonal (M : Matrix κ κ ℂ) (G : Matrix κ ι ℂ) (i : ι) :
    (G.conjTranspose * M * G) i i = star (G.col i) ⬝ᵥ M.mulVec (G.col i) := by
  rw [Matrix.mul_assoc]
  rfl

theorem weighted_gram_nonneg (M : Matrix κ κ ℂ) (hM : M.PosSemidef)
    (G : Matrix κ ι ℂ) (z : ι → ℝ) (hz : ∀ i, 0 < z i) :
    0 ≤ ∑ i, ((G.conjTranspose * M * G) i i).re / z i := by
  apply Finset.sum_nonneg
  intro i _
  rw [gram_diagonal]
  exact div_nonneg (hM.re_dotProduct_nonneg _) (hz i).le

theorem mul_eq_zero_of_weighted_gram_zero (M : Matrix κ κ ℂ) (hM : M.PosSemidef)
    (G : Matrix κ ι ℂ) (z : ι → ℝ) (hz : ∀ i, 0 < z i)
    (he : (∑ i, ((G.conjTranspose * M * G) i i).re / z i) = 0) : M*G = 0 := by
  have hn i : 0 ≤ ((G.conjTranspose * M * G) i i).re / z i := by
    rw [gram_diagonal]
    exact div_nonneg (hM.re_dotProduct_nonneg _) (hz i).le
  have hd := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp he
  ext j i
  have hr := (div_eq_zero_iff.mp (hd i (Finset.mem_univ _))).resolve_right (hz i).ne'
  rw [gram_diagonal] at hr
  have hi := (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg (G.col i))).2
  have hk := (hM.dotProduct_mulVec_zero_iff (G.col i)).mp (Complex.ext hr hi.symm)
  exact congrFun hk j

variable [DecidableEq ι]

noncomputable def graphColumns (z : ι → ℝ) : Matrix (ι ⊕ ι) ι ℂ :=
  fromRows 1 (diagonal (fun i => (z i : ℂ)))

theorem graph_gram_diag (U T H : Matrix ι ι ℂ) (z : ι → ℝ) (i : ι) :
    let G := graphColumns z
    let M := fromBlocks U (-T) (-T.conjTranspose) H
    ((G.conjTranspose * M * G) i i).re =
      (U i i).re - 2 * z i * (T i i).re + (z i)^2 * (H i i).re := by
  dsimp only
  rw [Matrix.mul_assoc, graphColumns, Matrix.fromBlocks_mul_fromRows,
    Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows]
  simp [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_conjTranspose,
    Matrix.conjTranspose_apply, Complex.mul_re]
  ring

theorem block_dual_inequality (U T H : Matrix ι ι ℂ)
    (hM : (fromBlocks U (-T) (-T.conjTranspose) H).PosSemidef)
    (z : ι → ℝ) (hz : ∀ i, 0 < z i) :
    2 * ∑ i, (T i i).re ≤ ∑ i, ((U i i).re / z i + z i * (H i i).re) := by
  have h := weighted_gram_nonneg _ hM (graphColumns z) z hz
  have ex i : (((graphColumns z).conjTranspose * fromBlocks U (-T) (-T.conjTranspose) H *
        graphColumns z) i i).re / z i =
      (U i i).re / z i + z i * (H i i).re - 2 * (T i i).re := by
    rw [graph_gram_diag]
    field_simp [(hz i).ne']
    ring
  simp only [ex, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  linarith

theorem fixed_of_block_dual_equality (U T H : Matrix ι ι ℂ)
    (hM : (fromBlocks U (-T) (-T.conjTranspose) H).PosSemidef) (hH : H.IsHermitian)
    (z : ι → ℝ) (hz : ∀ i, 0 < z i)
    (sat : 2 * ∑ i, (T i i).re = ∑ i, ((U i i).re / z i + z i * (H i i).re)) :
    let Z := diagonal (fun i => (z i : ℂ))
    U = Z*H*Z := by
  let Z := diagonal (fun i => (z i : ℂ))
  let M := fromBlocks U (-T) (-T.conjTranspose) H
  have ex i : (((graphColumns z).conjTranspose * M * graphColumns z) i i).re / z i =
      (U i i).re / z i + z i * (H i i).re - 2*(T i i).re := by
    dsimp only [M]
    rw [graph_gram_diag]
    field_simp [(hz i).ne']
    ring
  have hzsum : (∑ i, (((graphColumns z).conjTranspose * M * graphColumns z) i i).re / z i) = 0 := by
    simp only [ex, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  have h := mul_eq_zero_of_weighted_gram_zero M hM (graphColumns z) z hz hzsum
  change fromBlocks U (-T) (-T.conjTranspose) H * fromRows 1 Z = 0 at h
  rw [fromBlocks_mul_fromRows, Matrix.mul_one, Matrix.mul_one, Matrix.neg_mul] at h
  have top : U = T*Z := by
    ext i j
    have hi := congrArg (fun K : Matrix (ι ⊕ ι) ι ℂ => K (Sum.inl i) j) h
    change U i j + -((T*Z) i j) = 0 at hi
    exact sub_eq_zero.mp hi
  have bot : T.conjTranspose = H*Z := by
    ext i j
    have hi := congrArg (fun K : Matrix (ι ⊕ ι) ι ℂ => K (Sum.inr i) j) h
    change -(T.conjTranspose i j) + (H*Z) i j = 0 at hi
    exact (neg_add_eq_zero.mp hi)
  have hZ : Z.conjTranspose = Z := by
    dsimp [Z]
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp
  have ht := congrArg Matrix.conjTranspose bot
  rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul, hZ, hH.eq] at ht
  exact top.trans (congrArg (fun B => B * Z) ht)

end SpikePhase

namespace SpikePhase
open Matrix OMA.S_arxiv_2606_14687 MeasureTheory

/-- Exactly the projected centered eigenvector appearing in the candidate
statement, with the phase vector as the test direction. -/
theorem centered_phase_eq_zero {d : ℕ} (J W : Mat d) (v w : Vec d)
    (hJ : J.transpose = -J) (hW : W.transpose = W) (hc : J*W = W*J)
    {θ : ℝ} (hθ : θ ≠ 0) (a : ℝ)
    (hw : isTopUnitVector (θ • projector v + W) w) (hov : 0 < realDot w v) :
    realDot (J.mulVec v) (w - a • v) = 0 := by
  obtain ⟨_, eig, he, _⟩ := hw
  have hp : v ⬝ᵥ w ≠ 0 := by
    rw [dotProduct_comm]
    exact hov.ne'
  have he' : (θ • Matrix.vecMulVec v v + W).mulVec w = eig • w := he
  have hz := phase_coordinate_zero J W hJ hW hc hθ v w hp he'
  change (J.mulVec v) ⬝ᵥ (w - a • v) = 0
  rw [dotProduct_sub, dotProduct_smul, dotProduct_comm (J.mulVec v) w, hz,
    dotProduct_comm (J.mulVec v) v, skew_quadratic J hJ v, smul_zero, sub_self]

/-- The characteristic function in this direction equals one for each
dimension and each deterministic scaling of a phase-symmetric model. -/
theorem phase_characteristic_eq_one {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (J : Mat d) (v : Vec d)
    (W : Ω → Mat d) (w : Ω → Vec d) (hJ : J.transpose = -J)
    {θ : ℝ} (hθ : θ ≠ 0) (scale a : ℝ)
    (hw : ∀ᵐ g ∂μ, (W g).transpose = W g ∧ J * W g = W g * J ∧
      isTopUnitVector (θ • projector v + W g) (w g) ∧ 0 < realDot (w g) v) :
    (∫ g, Complex.exp (Complex.I *
      ((scale * realDot (J.mulVec v) (w g - a • v) : ℝ) : ℂ)) ∂μ) = 1 := by
  calc
    _ = ∫ _, (1 : ℂ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hw] with g hg
      obtain ⟨hs, hc, he, ho⟩ := hg
      rw [centered_phase_eq_zero J (W g) v (w g) hJ hs hc hθ a he ho]
      simp
    _ = _ := by simp

end SpikePhase


/-! A scalar variational construction of the dual certificate, valid for every
symmetric stochastic variance matrix whose two-step transition is positive. -/
namespace PhaseOptimizer
open Finset Filter
open scoped Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def mix (P : ι → ι → ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, P i j * x j

noncomputable def value (P : ι → ι → ℝ) (a : ι) (θ : ℝ) (x : ι → ℝ) : ℝ :=
  θ*x a + 2*∑ i, Real.sqrt (x i) * Real.sqrt (mix P x i)

theorem mix_nonneg {P : ι → ι → ℝ} (hP : ∀ i j, 0 ≤ P i j) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (i : ι) : 0 ≤ mix P x i :=
  sum_nonneg fun j _ => mul_nonneg (hP i j) (hx j)

private theorem mix_scale (P : ι → ι → ℝ) (x : ι → ℝ) (t : ℝ) (i : ι) :
    mix P (fun j => t*x j) i = t * mix P x i := by
  simp only [mix, Finset.mul_sum, mul_left_comm]

theorem value_scale (P : ι → ι → ℝ) (a : ι) (θ t : ℝ) (ht : 0 ≤ t) (x : ι → ℝ) :
    value P a θ (fun i => t*x i) = t * value P a θ x := by
  unfold value
  simp only [mix_scale, Real.sqrt_mul ht, mul_assoc]
  have h (i : ι) : Real.sqrt t * (Real.sqrt (x i) * (Real.sqrt t * Real.sqrt (mix P x i))) =
      t*(Real.sqrt (x i)*Real.sqrt (mix P x i)) := by
    rw [← Real.mul_self_sqrt ht]; ring_nf
    simp [Real.mul_self_sqrt ht]
  simp only [h, ← Finset.mul_sum]
  ring

private theorem value_continuous (P : ι → ι → ℝ) (a : ι) (θ : ℝ) :
    Continuous (value P a θ) := by unfold value mix; fun_prop

/-- An optimizing probability vector dominates the objective on the entire
nonnegative cone after scaling by the mass. -/
theorem cone_bound (P : ι → ι → ℝ) (a : ι) (θ : ℝ) (s : ι → ℝ)
    (hm : ∀ x ∈ stdSimplex ℝ ι, value P a θ x ≤ value P a θ s)
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hn : 0 < ∑ i, x i) :
    value P a θ x ≤ (∑ i, x i) * value P a θ s := by
  let t := ∑ i, x i
  have ht : 0 < t := hn
  have hs : (fun i => t⁻¹ * x i) ∈ stdSimplex ℝ ι := by
    refine ⟨fun i => mul_nonneg (inv_nonneg.mpr ht.le) (hx i), ?_⟩
    rw [← mul_sum]
    exact inv_mul_cancel₀ ht.ne'
  have h := hm _ hs
  rw [value_scale P a θ _ (inv_nonneg.mpr ht.le)] at h
  calc
    _ = t*(t⁻¹*value P a θ x) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h ht.le

private def delta (i j : ι) : ℝ := if i=j then 1 else 0

private theorem delta_nonneg (i j : ι) : 0 ≤ delta i j := by unfold delta; split <;> norm_num

private theorem mix_add_atom (P : ι → ι → ℝ) (s : ι → ℝ) (i : ι) (t : ℝ) (j : ι) :
    mix P (fun k => s k+t*delta i k) j = mix P s j+t*P j i := by
  classical
  simp only [mix, mul_add, sum_add_distrib, delta, mul_ite, mul_one, mul_zero,
    ← ite_and, sum_ite_eq, mem_univ, if_true]
  simp [mul_comm]

private theorem total_add_atom (s : ι → ℝ) (hs : ∑ i, s i=1) (i : ι) (t : ℝ) :
    (∑ k, (s k+t*delta i k))=1+t := by
  simp [delta, sum_add_distrib, mul_ite, hs]

theorem zero_support_closed {P : ι → ι → ℝ} (hP : ∀ i j, 0 ≤ P i j)
    (a : ι) {θ : ℝ} (hθ : 0 ≤ θ) {s : ι → ℝ} (hs : s ∈ stdSimplex ℝ ι)
    (hm : ∀ x ∈ stdSimplex ℝ ι, value P a θ x ≤ value P a θ s)
    (i : ι) (hi : s i = 0) : mix P s i = 0 := by
  have ps := mix_nonneg hP hs.1
  by_contra hn
  have hp : 0 < mix P s i := lt_of_le_of_ne (ps i) (Ne.symm hn)
  let c := value P a θ s
  have hc : 0 ≤ c := add_nonneg (mul_nonneg hθ (hs.1 a))
    (mul_nonneg (by norm_num) (sum_nonneg fun j _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  let t := mix P s i / (c+1)^2
  have hcp : 0 < c+1 := by linarith
  have ht : 0 < t := div_pos hp (sq_pos_of_pos hcp)
  let x := fun k => s k+t*delta i k
  have hx j : s j ≤ x j := by dsimp [x]; linarith [mul_nonneg ht.le (delta_nonneg i j)]
  have hq j : mix P s j ≤ mix P x j := by
    change _ ≤ mix P (fun k => s k+t*delta i k) j
    rw [mix_add_atom]
    linarith [mul_nonneg ht.le (hP j i)]
  have hxsum : ∑ j, x j = 1+t := total_add_atom s hs.2 i t
  have upper := cone_bound P a θ s hm x (fun j => (hs.1 j).trans (hx j))
    (by rw [hxsum]; linarith)
  rw [hxsum] at upper
  let f := fun j => Real.sqrt (s j) * Real.sqrt (mix P s j)
  let g := fun j => Real.sqrt (x j) * Real.sqrt (mix P x j)
  have single : g i-f i ≤ ∑ j, (g j-f j) := by
    apply single_le_sum (fun j _ => sub_nonneg.mpr
      (mul_le_mul (Real.sqrt_le_sqrt (hx j)) (Real.sqrt_le_sqrt (hq j))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (mem_univ i)
  have hxi : x i=t := by simp [x, delta, hi]
  have single' : Real.sqrt t*Real.sqrt (mix P s i) ≤ (∑ j, g j) - ∑ j, f j := by
    rw [sum_sub_distrib] at single
    dsimp only [g,f] at single ⊢
    rw [hi, Real.sqrt_zero, zero_mul, sub_zero, hxi] at single
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hq i)) (Real.sqrt_nonneg t)).trans single
  have lower : value P a θ s + 2*(Real.sqrt t*Real.sqrt (mix P s i)) ≤ value P a θ x := by
    change θ*s a + 2*(∑ j, f j) + _ ≤ θ*x a + 2*(∑ j, g j)
    linarith [mul_le_mul_of_nonneg_left (hx a) hθ]
  have h := lower.trans upper
  change c + 2*(Real.sqrt t*Real.sqrt (mix P s i)) ≤ (1+t)*c at h
  have hsqrt : Real.sqrt t = Real.sqrt (mix P s i)/(c+1) := by
    simp [t, Real.sqrt_div hp.le, Real.sqrt_sq_eq_abs, abs_of_pos hcp]
  rw [hsqrt] at h
  have hh : (Real.sqrt (mix P s i)/(c+1))*Real.sqrt (mix P s i) = mix P s i/(c+1) := by
    rw [div_mul_eq_mul_div, Real.mul_self_sqrt hp.le]
  rw [hh] at h
  dsimp only [t] at h
  field_simp at h
  nlinarith [mul_pos hp hcp]

/-- Positivity reaches every coordinate whenever two transitions connect any
pair. The diagonal entries of P ensure the square roots are differentiable. -/
theorem max_positive {P : ι → ι → ℝ} (hP : ∀ i j, 0 ≤ P i j)
    (hTwo : ∀ i j, ∃ k, 0 < P i k ∧ 0 < P k j)
    (a : ι) {θ : ℝ} (hθ : 0 ≤ θ) {s : ι → ℝ} (hs : s ∈ stdSimplex ℝ ι)
    (hm : ∀ x ∈ stdSimplex ℝ ι, value P a θ x ≤ value P a θ s) :
    ∀ i, 0 < s i := by
  have next {i j : ι} (hsi : s i = 0) (hij : 0 < P i j) : s j=0 := by
    have h := zero_support_closed hP a hθ hs hm i hsi
    exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (hP i k) (hs.1 k))).mp h j (mem_univ _))).resolve_left hij.ne'
  intro i
  by_contra hn
  have hi := le_antisymm (le_of_not_gt hn) (hs.1 i)
  have hall j : s j=0 := by
    obtain ⟨k,hik,hkj⟩ := hTwo i j
    exact next (next hi hik) hkj
  have := hs.2
  simp [hall] at this


noncomputable def weight (P : ι → ι → ℝ) (s : ι → ℝ) (i : ι) :=
  Real.sqrt (s i) / Real.sqrt (mix P s i)

private theorem affine_deriv (u v : ℝ) : HasDerivAt (fun t : ℝ => u+t*v) v 0 := by
  simpa only [Pi.add_def, zero_add, one_mul, id_eq] using (hasDerivAt_const (0:ℝ) u).add ((hasDerivAt_id (0:ℝ)).mul_const v)

theorem stationary_coordinate {P : ι → ι → ℝ} (hP : ∀ j k, 0 ≤ P j k)
    (hSym : ∀ j k, P j k = P k j) (a : ι) (θ : ℝ) {s : ι → ℝ}
    (hs : s ∈ stdSimplex ℝ ι) (hp : ∀ j, 0 < s j) (hp' : ∀ j, 0 < mix P s j)
    (hm : ∀ x ∈ stdSimplex ℝ ι, value P a θ x ≤ value P a θ s) (i : ι) :
    value P a θ s = θ*delta i a+(weight P s i)⁻¹+mix P (weight P s) i := by
  let c := value P a θ s
  let z := weight P s
  let x := fun (t : ℝ) (j : ι) => s j+t*delta i j
  let g := fun (t : ℝ) j => Real.sqrt (s j+t*delta i j) * Real.sqrt (mix P s j+t*P j i)
  have val (t : ℝ) : value P a θ (x t) = θ*(s a+t*delta i a)+2*∑ j, g t j := by
    simp only [value, x, mix_add_atom, g]
  have hd j : HasDerivAt (fun t => g t j) ((delta i j / z j + z j*P j i)/2) 0 := by
    have h1 := (affine_deriv (s j) (delta i j)).sqrt (by simpa using (hp j).ne')
    have h2 := (affine_deriv (mix P s j) (P j i)).sqrt (by simpa using (hp' j).ne')
    convert h1.mul h2 using 1
    all_goals try rfl
    change (delta i j/(Real.sqrt (s j)/Real.sqrt (mix P s j)) + Real.sqrt (s j)/Real.sqrt (mix P s j)*P j i)/2 = _
    simp only [zero_mul, add_zero]
    field_simp [(Real.sqrt_pos.mpr (hp j)).ne', (Real.sqrt_pos.mpr (hp' j)).ne']
    <;> ring
  have hdv := ((affine_deriv (s a) (delta i a)).const_mul θ).add
    ((HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hd j)).const_mul 2)
  have hc := hdv.sub ((affine_deriv 1 1).mul_const c)
  let obj := fun t => value P a θ (x t) - (1+t)*c
  have hloc : IsLocalMax obj 0 := by
    filter_upwards [Ioi_mem_nhds (show -s i < 0 by linarith [hp i]),
      Ioi_mem_nhds (show (-1:ℝ)<0 by norm_num)] with t ht ht'
    have hn (j : ι) : 0 ≤ x t j := by
      by_cases e : i=j
      · subst j; simp [x,delta]; change -s i < t at ht; linarith
      · simpa [x,delta,e] using (hp j).le
    have total : ∑ j, x t j = 1+t := total_add_atom s hs.2 i t
    have h := cone_bound P a θ s hm _ hn (by rw [total]; change -1 < t at ht'; linarith)
    rw [total] at h
    change obj t ≤ obj 0
    simpa [obj, x, c] using sub_nonpos.mpr h
  have he := hloc.hasDerivAt_eq_zero
    (show HasDerivAt obj _ 0 by simpa only [obj, val, mul_one, one_mul, Pi.add_def, Pi.sub_def] using hc)
  have hs' : 2*(∑ j, (delta i j/z j + z j*P j i)/2) = (z i)⁻¹+mix P z i := by
    rw [mul_sum]
    calc
      _ = ∑ j, (delta i j/z j + z j*P j i) := by
        apply sum_congr rfl; intro j _; ring
      _ = _ := by
        rw [sum_add_distrib]
        simp only [delta, ite_div, zero_div, one_div, sum_ite_eq, mem_univ, if_true]
        congr 1
        exact sum_congr rfl fun j _ => by rw [hSym j i, mul_comm]
  change c = θ * delta i a + (z i)⁻¹ + mix P z i
  linarith only [he, hs']

/-- An interior optimizer, positive diagonal scaling, stationarity,
fixed-point identity, and a uniform bound on every diagonal scale. -/
theorem exists_certificate (P : ι → ι → ℝ) (hP : ∀ i j, 0 ≤ P i j)
    (hSym : ∀ i j, P i j=P j i) (hrow : ∀ i, ∑ j, P i j=1)
    (hTwo : ∀ i j, ∃ k, 0<P i k ∧ 0<P k j) (a : ι) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∃ (s z : ι → ℝ) (c : ℝ), s ∈ stdSimplex ℝ ι ∧ (∀ i, 0<s i) ∧
      (∀ i, 0 < z i) ∧ (∀ i, s i=z i^2*mix P s i) ∧
      (∀ i, c=(if i=a then θ else 0)+(z i)⁻¹+mix P z i) ∧
      c≤θ+2 ∧ (∀ i, 1/(θ+2) ≤ z i) := by
  have hne : (stdSimplex ℝ ι).Nonempty := ⟨_, single_mem_stdSimplex ℝ a⟩
  obtain ⟨s,hs,hm⟩ := (isCompact_stdSimplex ℝ ι).exists_isMaxOn hne (value_continuous P a θ).continuousOn
  have H : ∀ x ∈ stdSimplex ℝ ι, value P a θ x ≤ value P a θ s := fun x hx => hm hx
  have hp := max_positive hP hTwo a hθ hs H
  have hmix (i : ι) : 0 < mix P s i := by
    obtain ⟨j,hj,_⟩ := hTwo i i
    exact (mul_pos hj (hp j)).trans_le (single_le_sum (fun k _ => mul_nonneg (hP i k) (hs.1 k)) (mem_univ j))
  let z := weight P s
  have hz i : 0<z i := div_pos (Real.sqrt_pos.mpr (hp i)) (Real.sqrt_pos.mpr (hmix i))
  have Hc i : value P a θ s = (if i=a then θ else 0)+(z i)⁻¹+mix P z i := by
    simpa [delta, mul_ite, z] using stationary_coordinate hP hSym a θ hs hp hmix H i
  have hc : value P a θ s ≤ θ+2 := by
    have total : ∑ i, mix P s i = 1 := by
      unfold mix
      rw [sum_comm]
      simpa only [← sum_mul, show ∀ j, ∑ i, P i j=1 from fun j => by
        simpa only [fun i => hSym i j] using hrow j, one_mul] using hs.2
    have hsum : 2*(∑ i, Real.sqrt (s i)*Real.sqrt (mix P s i)) ≤ 2 := by
      rw [mul_sum]
      calc
        _ ≤ ∑ i, (s i+mix P s i) := by
          apply sum_le_sum
          intro i _
          nlinarith [sq_nonneg (Real.sqrt (s i)-Real.sqrt (mix P s i)),
            Real.sq_sqrt (hs.1 i), Real.sq_sqrt (hmix i).le]
        _ = _ := by rw [sum_add_distrib, hs.2, total]; norm_num
    have hl := mul_le_mul_of_nonneg_left (mem_Icc_of_mem_stdSimplex hs a).2 hθ
    change θ*s a + _ ≤ _
    linarith
  refine ⟨s,z,_,hs,hp,hz,?_,Hc,hc,?_⟩
  · intro i
    dsimp [z,weight]
    rw [div_pow, Real.sq_sqrt (hp i).le, Real.sq_sqrt (hmix i).le,
      div_mul_cancel₀ _ (hmix i).ne']
  · intro i
    have hn := mix_nonneg hP (fun j => (hz j).le) i
    have ha : (0:ℝ) ≤ (if i=a then θ else 0) := by split <;> positivity
    have h : 1/z i ≤ θ+2 := by rw [one_div]; linarith [Hc i]
    rw [div_le_iff₀ (hz i)] at h
    rw [div_le_iff₀ (by linarith : 0<θ+2)]
    linarith only [show 1 ≤ z i*(θ+2) by simpa only [mul_comm] using h]

end PhaseOptimizer


namespace PhaseOptimizer
open Matrix Finset OMA.S_arxiv_2606_14687
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def diagReal (s : ι → ℝ) : Matrix ι ι ℂ := diagonal (fun i => (s i : ℂ))

private theorem diagReal_star (s : ι → ℝ) : (diagReal s).conjTranspose = diagReal s := by
  rw [diagReal, diagonal_conjTranspose]
  congr 1
  funext i
  simp

private theorem diagReal_mul (s z : ι → ℝ) :
    diagReal s*diagReal z = diagReal (fun i => s i*z i) := by
  simp [diagReal, diagonal_mul_diagonal]

private theorem weighted_mix (P : ι → ι → ℝ) (hSym : ∀ i j, P i j=P j i) (z u : ι → ℝ) :
    (∑ i, z i*mix P u i) = ∑ i, u i*mix P z i := by
  simp only [mix, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  rw [hSym j i]; ring

private theorem certificate_identity (P : ι → ι → ℝ) (hp : ∀ i j, P i j=P j i)
    (z u : ι → ℝ) (hu : ∑ i, u i=1) (a : ι) (θ c : ℝ)
    (h : ∀ i, c = (if i=a then θ else 0)+(z i)⁻¹+mix P z i) :
    (∑ i, (u i / z i + z i * mix P u i)) = c - θ*u a := by
  rw [sum_add_distrib, weighted_mix P hp]
  have he := sum_congr (s₁ := (univ : Finset ι)) rfl fun i _ => congrArg (u i * ·) (h i)
  simp only [mul_add, sum_add_distrib, ← sum_mul, hu, one_mul, mul_ite, mul_zero, sum_ite_eq',
    mem_univ, if_true, ← div_eq_mul_inv] at he
  linarith only [he]

private theorem diagonal_block_feasible (s z p : ι → ℝ) (hp : ∀ i, 0≤p i)
    (hs : ∀ i, s i=z i^2*p i) :
    (fromBlocks (diagReal s) (-(diagReal fun i => z i*p i))
      (-(diagReal fun i => z i*p i).conjTranspose) (diagReal p)).PosSemidef := by
  let f := fun i => z i*Real.sqrt (p i)
  let g := fun i => -Real.sqrt (p i)
  let B := fromRows (diagReal f) (diagReal g)
  have pB := posSemidef_self_mul_conjTranspose B
  have b : B*B.conjTranspose =
      fromBlocks (diagReal s) (-(diagReal fun i => z i*p i))
      (-(diagReal fun i => z i*p i).conjTranspose) (diagReal p) := by
    simp only [B, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromRows_mul_fromCols,
      diagReal_star, diagReal_mul]
    have hneg (x : ι → ℝ) : -(diagReal x) = diagReal (fun i => -x i) := by
      simp [diagReal, diagonal_neg]
    rw [hneg]
    congr 1 <;> apply congrArg diagReal <;> funext i <;> dsimp only [f,g]
    · rw [hs]; nlinarith [Real.sq_sqrt (hp i), show
        (z i*Real.sqrt (p i))*(z i*Real.sqrt (p i)) = z i^2*(Real.sqrt (p i))^2 by ring]
    · calc _ = -(z i*(Real.sqrt (p i))^2) := by ring
           _ = _ := by rw [Real.sq_sqrt (hp i)]
    · calc _ = -(z i*(Real.sqrt (p i))^2) := by ring
           _ = _ := by rw [Real.sq_sqrt (hp i)]
    · nlinarith [Real.sq_sqrt (hp i)]
  exact b ▸ pB

private theorem objective_eq {d : ℕ} (a : Fin d) (θ : ℝ) (U T : CMat d) :
    dualObjective (θ • projector (Pi.single a 1)) U T = θ*(U a a).re + 2*∑ i, (T i i).re := by
  have he : complexMatrix (θ • projector (Pi.single a 1)) = Matrix.single a a (θ:ℂ) := by
    ext i j
    by_cases ei:i=a <;> by_cases ej:j=a <;> simp_all [complexMatrix,projector,Matrix.smul_apply,
      Matrix.single_apply, Pi.single_apply, eq_comm]
  unfold dualObjective
  rw [he, Matrix.trace_single_mul]
  simp [Matrix.trace,Matrix.diag_apply,Complex.mul_re]

/-- Construct a diagonal optimizer for the project's full complex SDP and
characterize every optimizer by a single fixed-point equation. -/
theorem actual_dual_certificate {d k : ℕ} (A : Fin k → Mat d) (P : Fin d → Fin d → ℝ)
    (hP : ∀ i j, 0≤P i j) (symm : ∀ i j, P i j=P j i) (row : ∀ i, ∑ j, P i j=1)
    (two : ∀ i j, ∃ l, 0<P i l ∧ 0<P l j)
    (preserve : ∀ s, covarianceMap A (diagReal s) = diagReal (mix P s))
    (readDiag : ∀ (U : CMat d) i, ((covarianceMap A U) i i).re = mix P (fun j => (U j j).re) i)
    (a : Fin d) {θ : ℝ} (hθ : 0≤θ) :
    ∃ s z : Fin d → ℝ, s ∈ stdSimplex ℝ (Fin d) ∧ (∀ i, 0<s i) ∧
      (∀ i, 0<z i ∧ 1/(θ+2)≤z i) ∧ (∀ i, s i=(z i)^2*mix P s i) ∧
      dualOptimizer (θ • projector (Pi.single a 1)) A (diagReal s) ∧
      (∀ U : CMat d, dualOptimizer (θ • projector (Pi.single a 1)) A U →
        U=diagReal z*covarianceMap A U*diagReal z) := by
  classical
  obtain ⟨s,z,c,hs,hpos,hz,hfix,hc,_,hmin⟩ := exists_certificate P hP symm row two a hθ
  let T := diagReal (fun i => z i*mix P s i)
  let S := diagReal s
  let M := θ • projector (show Vec d from Pi.single a 1)
  have hf : dualFeasible A S T := by
    refine ⟨?_,?_⟩
    · simpa [S,diagReal,Matrix.trace_diagonal,← Complex.ofReal_sum] using congrArg Complex.ofReal hs.2
    · change (fromBlocks (diagReal s) (-T) (-T.conjTranspose) _).PosSemidef
      rw [preserve]
      exact diagonal_block_feasible s z _ (mix_nonneg hP hs.1) hfix
  have vmax : dualObjective M S T = c := by
    rw [objective_eq]
    simp only [S,T,diagReal,diagonal_apply_eq,Complex.ofReal_re]
    have hid := certificate_identity P symm z s hs.2 a θ c hc
    have hr i : s i/z i = z i*mix P s i := by
      rw [div_eq_iff (hz i).ne',hfix]; ring
    simp only [hr, ← two_mul, ← mul_sum] at hid
    linarith
  have bound (U V : CMat d) (hu : dualFeasible A U V) :
      dualObjective M U V ≤ c ∧ (dualObjective M U V=c →
         U=diagReal z*covarianceMap A U*diagReal z) := by
    let u := fun i => (U i i).re
    have hsum : ∑ i, u i=1 := by
      simpa [u,Matrix.trace, Matrix.diag_apply] using congrArg Complex.re hu.1
    have hid := certificate_identity P symm z u hsum a θ c hc
    have hj := SpikePhase.block_dual_inequality U V (covarianceMap A U) hu.2 z hz
    rw [objective_eq]
    have he : (∑ i, ((U i i).re/z i+z i*((covarianceMap A U) i i).re))=c-θ*u a := by
      simpa only [readDiag,u] using hid
    constructor
    · rw [he] at hj
      change θ*u a + _ ≤ _
      linarith
    · intro hx
      have hHerm : (covarianceMap A U).IsHermitian := hu.2.isHermitian.submatrix (f := Sum.inr)
      apply SpikePhase.fixed_of_block_dual_equality U V (covarianceMap A U) hu.2 hHerm z hz
      rw [he]; change θ*u a + _ = c at hx; linarith
  refine ⟨s,z,hs,hpos,fun i => ⟨hz i,hmin i⟩,hfix,⟨T,hf,?_⟩,?_⟩
  · intro U V hfe
    exact vmax ▸ (bound U V hfe).1
  · rintro U ⟨V,hu,H⟩
    apply (bound U V hu).2
    exact le_antisymm (bound U V hu).1 (vmax ▸ H S T hf)

end PhaseOptimizer


/-! Compute the covariance on arbitrary complex test matrices for the
realification of a Hermitian Gaussian ensemble, before normalization. -/
namespace SpikePhase.Cov
open Matrix Finset
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

def skewEdge {R : Type*} [Ring R] (i j : ι) : Matrix ι ι R := single i j 1 - single j i 1

def symEdge {R : Type*} [Ring R] (i j : ι) : Matrix ι ι R := single i j 1 + single j i 1

def realEdge {R : Type*} [Ring R] (i j : ι) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  fromBlocks (symEdge i j) 0 0 (symEdge i j)

def imagEdge {R : Type*} [Ring R] (i j : ι) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  fromBlocks 0 (-(skewEdge i j)) (skewEdge i j) 0

noncomputable def raw (U : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) :=
  (∑ i, ∑ j, realEdge i j*U*realEdge i j) + ∑ i, ∑ j, imagEdge i j*U*imagEdge i j

private theorem skew_sandwich (i j : ι) (S : Matrix ι ι ℂ) :
    skewEdge i j*S*skewEdge i j =
      (single i j (S j i) - single i i (S j j)) -
      (single j j (S i i) - single j i (S i j)) := by
  simp [skewEdge,sub_mul,mul_sub,Matrix.single_mul_mul_single]
  <;> abel

theorem skew_cov (S : Matrix ι ι ℂ) :
    (∑ i, ∑ j, skewEdge i j*S*skewEdge i j) =
      (2:ℂ) • (S.transpose - diagonal (fun _ : ι => S.trace)) := by
  simp_rw [skew_sandwich]
  ext a b
  by_cases e : a=b
  · subst b
    simp [Matrix.sum_apply,Matrix.single_apply,ite_and,sum_sub_distrib,Matrix.trace,
      Matrix.diag_apply,Matrix.smul_apply,Matrix.transpose_apply]
    ring
  · have hd (i : ι) : ¬(i=a ∧ i=b) := fun h => e (h.1.symm.trans h.2)
    simp [Matrix.sum_apply,Matrix.single_apply,ite_and,sum_sub_distrib,Matrix.smul_apply,
      Matrix.transpose_apply,e,hd]
    ring_nf
    simp [sum_add_distrib]
    <;> ring

private theorem block_sandwich (X Y V T : Matrix ι ι ℂ) (i j : ι) :
    let E := symEdge (R := ℂ) i j
    let K := skewEdge (R := ℂ) i j
    realEdge i j * fromBlocks X Y V T * realEdge i j =
      fromBlocks (E*X*E) (E*Y*E) (E*V*E) (E*T*E) ∧
    imagEdge i j * fromBlocks X Y V T * imagEdge i j =
      fromBlocks (-(K*T*K)) (K*V*K) (K*Y*K) (-(K*X*K)) := by
  simp [realEdge,imagEdge,fromBlocks_multiply]

private theorem sum_blocks {τ : Type*} [Fintype τ] (X Y V T : τ → Matrix ι ι ℂ) :
    (∑ j, fromBlocks (X j) (Y j) (V j) (T j)) =
    fromBlocks (∑ j, X j) (∑ j, Y j) (∑ j, V j) (∑ j, T j) := by
  ext (i|i) (j|j) <;> simp [Matrix.sum_apply]

noncomputable def plus (S : Matrix ι ι ℂ) := (2:ℂ) • (S.transpose + diagonal (fun _ : ι => S.trace))
noncomputable def minus (S : Matrix ι ι ℂ) := (2:ℂ) • (S.transpose - diagonal (fun _ : ι => S.trace))

theorem raw_blocks (X Y V T : Matrix ι ι ℂ) :
    raw (fromBlocks X Y V T) =
      fromBlocks (plus X-minus T) (plus Y+minus V) (plus V+minus Y) (plus T-minus X) := by
  unfold raw
  simp only [fun i j => (block_sandwich X Y V T i j).1,
    fun i j => (block_sandwich X Y V T i j).2, sum_blocks, sum_neg_distrib]
  have h (B : Matrix ι ι ℂ) :
      (∑ i, ∑ j, symEdge i j*B*symEdge i j) = plus B := SpikeGOE.goe_covariance_formula B
  simp only [h,skew_cov,minus,Matrix.fromBlocks_add,sub_eq_add_neg]

private def swap : ι ⊕ ι → ι ⊕ ι := Sum.elim Sum.inr Sum.inl

theorem raw_diagonal_entry (S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (a : ι ⊕ ι) :
    raw S a a = 2*(S.trace + S a a - S (swap a) (swap a)) := by
  rw [← fromBlocks_toBlocks S,raw_blocks]
  cases a <;> simp [plus,minus,swap,Matrix.trace,Matrix.diag_apply,Fintype.sum_sum_type,Matrix.smul_apply]
  <;> ring

theorem raw_diagonal (s : ι ⊕ ι → ℂ) :
    raw (diagonal s) = diagonal (fun a => 2*((∑ j,s j)+s a-s (swap a))) := by
  ext a b
  by_cases h : a=b
  · subst b
    simpa using raw_diagonal_entry (diagonal s) a
  · rw [← fromBlocks_toBlocks (diagonal s),raw_blocks]
    cases a <;> cases b <;> simp_all [plus,minus, Matrix.smul_apply,
      Matrix.toBlocks₁₁,Matrix.toBlocks₁₂,Matrix.toBlocks₂₁,Matrix.toBlocks₂₂,
      Matrix.trace,Matrix.diag_apply,Matrix.diagonal,Matrix.submatrix_apply,eq_comm]
    <;> ring

end SpikePhase.Cov


namespace SpikePhase
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Variances of the entries of the real representation of normalized GUE.
f interchanges the real and imaginary coordinates in each complex component. -/
noncomputable def profile (f : ι ≃ ι) (i j : ι) : ℝ :=
  (1+(if i=j then 1 else 0)-(if f i=j then 1 else 0))/(Fintype.card ι:ℝ)

theorem profile_mix (f : ι ≃ ι) (u : ι → ℝ) :
    PhaseOptimizer.mix (profile f) u = transition f u := by
  funext i
  simp only [PhaseOptimizer.mix,profile,transition,div_mul_eq_mul_div,← sum_div,sub_mul,add_mul,
    one_mul,ite_mul,zero_mul,sum_sub_distrib,sum_add_distrib,sum_ite_eq,mem_univ,if_true]

theorem profile_stochastic [Nonempty ι] (f : ι ≃ ι) (i : ι) : ∑ j, profile f i j=1 := by
  have h := congrFun (profile_mix f (fun _ => 1)) i
  simpa [PhaseOptimizer.mix,transition, Nat.cast_ne_zero.mpr Fintype.card_ne_zero] using h

theorem profile_symmetric (f : ι ≃ ι) (hf : Function.Involutive f) (i j : ι) :
    profile f i j=profile f j i := by
  have he : f i=j ↔ f j=i := by
    constructor
    · intro h; rw [← h]; exact hf i
    · intro h; rw [← h]; exact hf j
  simp only [profile,he,show (j=i)=(i=j) from propext eq_comm]

theorem profile_nonneg (f : ι ≃ ι) (i j : ι) : 0 ≤ profile f i j := by
  unfold profile
  split <;> split <;> positivity

theorem profile_paths (f : ι ≃ ι) (hf : Function.Involutive f) (hd : 2<Fintype.card ι) (i j : ι) :
    ∃ k, 0<profile f i k ∧ 0<profile f k j := by
  have hd' : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast (by omega : 0<Fintype.card ι)
  have e : ({f i,f j} : Finset ι).card < (univ : Finset ι).card := by
    rw [card_univ]
    exact (card_le_two).trans_lt hd
  obtain ⟨k,_,h⟩ := exists_mem_notMem_of_card_lt_card e
  simp only [mem_insert,mem_singleton,not_or] at h
  have e₂ : f k ≠ j := by intro he; exact h.2 (by rw [← he, hf])
  refine ⟨k,?_,?_⟩
  · unfold profile; rw [if_neg (Ne.symm h.1)]; split <;> positivity
  · unfold profile; rw [if_neg e₂]; split <;> positivity

theorem distinguished_weights_differ (f : ι ≃ ι) (hf : Function.Involutive f)
    (a : ι) (ha : f a ≠ a) (θ c : ℝ) (hθ : θ ≠ 0) (z : ι → ℝ)
    (h : ∀ i, c=(if i=a then θ else 0)+(z i)⁻¹+PhaseOptimizer.mix (profile f) z i) :
    z a ≠ z (f a) := by
  intro e
  have he : transition f z a = transition f z (f a) := by
    simp only [transition, hf a]; rw [e]
  have h₁ := h a
  have h₂ := h (f a)
  rw [if_pos rfl,profile_mix,e,he] at h₁
  simp only [profile_mix,if_neg ha,zero_add] at h₂
  exact hθ (by linarith)

end SpikePhase
