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
