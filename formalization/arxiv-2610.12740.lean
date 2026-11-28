
import OMAStatements.S_arxiv_2610_12740
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Intermediate theorems on critical sliced Wasserstein risk

Hengzhi He with Codex. Working Lean formalization of the mathematical note
under `manuscripts/arxiv-2610.12740.pdf` on the fork's `notes/arxiv-2610.12740` branch.
The declarations below are intermediate results for the full conjecture.
Checked with Lean 4.33.1 and the formal-conjectures project at
9097e2f90e66d2f6244209cb1c07f7120d17ec53.
-/

section

/-!
Two-point testing lower bound for Tran's actual powered sliced Wasserstein
minimax risk. This is the testing step: a construction yielding sufficiently
indistinguishable statistical experiments is still needed for a rate.
-/

namespace OMA.S_arxiv_2610_12740

open MeasureTheory
open scoped ENNReal

/-- A measurable event on which the absolute error exceeds a threshold
makes a quantitative contribution to expected absolute error. -/
theorem errorOnEvent {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {T : Ω → ℝ} {a δ : ℝ} {E : Set Ω} (hE : MeasurableSet E)
    (h : ∀ z ∈ E, δ ≤ |T z - a|) :
    ENNReal.ofReal δ * P E ≤ ∫⁻ z, ENNReal.ofReal |T z - a| ∂P := by
  rw [← lintegral_indicator_const hE]
  apply lintegral_mono
  intro z
  by_cases hz : z ∈ E
  · simpa [Set.indicator_of_mem hz] using ENNReal.ofReal_le_ofReal (h z hz)
  · simp [Set.indicator_of_notMem hz]

/-- Converting any test lower bound to a two-point absolute-loss lower bound.
The estimator can be any measurable real-valued function. -/
theorem twoPointAbsoluteLoss {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    {a b δ : ℝ} (hg : 2 * δ ≤ b - a) {e : ℝ≥0∞}
    (he : ∀ E : Set Ω, MeasurableSet E → e ≤ max (P E) (Q Eᶜ))
    (T : Ω → ℝ) (hT : Measurable T) :
    ENNReal.ofReal δ * e ≤ max (∫⁻ z, ENNReal.ofReal |T z - a| ∂P)
      (∫⁻ z, ENNReal.ofReal |T z - b| ∂Q) := by
  let E := {z | (a+b)/2 ≤ T z}
  have hE : MeasurableSet E := measurableSet_le measurable_const hT
  have h₀ := errorOnEvent P (T := T) (a := a) (δ := δ) hE (by
    intro z hz
    change (a+b)/2 ≤ T z at hz
    exact le_trans (by linarith : δ ≤ T z - a) (le_abs_self _))
  have h₁ := errorOnEvent Q (T := T) (a := b) (δ := δ) hE.compl (by
    intro z hz
    change ¬ (a+b)/2 ≤ T z at hz
    exact le_trans (by linarith [lt_of_not_ge hz] : δ ≤ -(T z - b)) (neg_le_abs _))
  rcases le_total (P E) (Q Eᶜ) with hlo | hhi
  · have hh := he E hE
    rw [max_eq_right hlo] at hh
    exact (mul_le_mul_of_nonneg_left hh zero_le).trans (h₁.trans (le_max_right _ _))
  · have hh := he E hE
    rw [max_eq_left hhi] at hh
    exact (mul_le_mul_of_nonneg_left hh zero_le).trans (h₀.trans (le_max_left _ _))

private theorem errorOnEventWithException {δ : ℝ} {Ω : Type*} [MeasurableSpace Ω] (L : Measure Ω) (F B : Set Ω)
      (hF : MeasurableSet F) (hB : MeasurableSet B) (f : Ω → ℝ)
      (h : ∀ z ∈ F ∩ Bᶜ, δ ≤ |f z|) :
      ENNReal.ofReal δ * L F ≤
        (∫⁻ z, ENNReal.ofReal |f z| ∂L) + ENNReal.ofReal δ * L B := by
    have hf : L F ≤ L (F ∩ Bᶜ) + L B := by
      apply le_trans (measure_mono (show F ⊆ (F ∩ Bᶜ) ∪ B by intro z hz; by_cases hb : z ∈ B; exact Or.inr hb; exact Or.inl ⟨hz,hb⟩))
      exact measure_union_le _ _
    have hi := errorOnEvent L (T := f) (a := 0) (δ := δ) (hF.inter hB.compl)
      (by simpa using h)
    have hi' : ENNReal.ofReal δ * L (F ∩ Bᶜ) ≤ ∫⁻ z, ENNReal.ofReal |f z| ∂L := by simpa using hi
    calc
      _ ≤ ENNReal.ofReal δ * (L (F ∩ Bᶜ) + L B) := mul_le_mul_of_nonneg_left hf zero_le
      _ = _ := mul_add _ _ _
      _ ≤ _ := add_le_add hi' le_rfl

/-- With random target values this is the testing step of the two-fuzzy-priors
method. The testing event is measurable in the data alone. The extra terms
are the probabilities under the two joint laws that the target fails to lie
on its respective side of the separation interval. -/
theorem fuzzyAbsoluteLossLower {Ω₀ Ω₁ Y : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace Ω₁] [MeasurableSpace Y]
    (P : Measure Ω₀) (Q : Measure Ω₁)
    (X₀ : Ω₀ → Y) (X₁ : Ω₁ → Y) (hX₀ : Measurable X₀) (hX₁ : Measurable X₁)
    (θ₀ : Ω₀ → ℝ) (θ₁ : Ω₁ → ℝ) (hθ₀ : Measurable θ₀) (hθ₁ : Measurable θ₁)
    (T : Y → ℝ) (hT : Measurable T) {a b δ : ℝ} (hab : 2 * δ ≤ b - a)
    {e : ℝ≥0∞} (he : ∀ A : Set Y, MeasurableSet A →
      e ≤ P (X₀ ⁻¹' A) + Q (X₁ ⁻¹' Aᶜ)) :
    ENNReal.ofReal δ * e ≤
      ((∫⁻ z, ENNReal.ofReal |T (X₀ z) - θ₀ z| ∂P) + ENNReal.ofReal δ * P {z | a < θ₀ z}) +
      ((∫⁻ z, ENNReal.ofReal |T (X₁ z) - θ₁ z| ∂Q) + ENNReal.ofReal δ * Q {z | θ₁ z < b}) := by
  let A := {z | (a+b)/2 ≤ T z}
  have hA : MeasurableSet A := measurableSet_le measurable_const hT
  have h₀ := errorOnEventWithException (δ := δ) (Ω := Ω₀) P (X₀ ⁻¹' A) {z | a < θ₀ z} (hX₀ hA) (measurableSet_lt measurable_const hθ₀)
      (fun z ↦ T (X₀ z) - θ₀ z) (by
        intro z hz
        have ha : (a+b)/2 ≤ T (X₀ z) := hz.1
        have hb : ¬ a < θ₀ z := hz.2
        exact le_trans (by linarith [le_of_not_gt hb] : δ ≤ T (X₀ z) - θ₀ z) (le_abs_self _))
  have h₁ := errorOnEventWithException (δ := δ) (Ω := Ω₁) Q (X₁ ⁻¹' Aᶜ) {z | θ₁ z < b} (hX₁ hA.compl) (measurableSet_lt hθ₁ measurable_const)
      (fun z ↦ T (X₁ z) - θ₁ z) (by
        intro z hz
        have ha : ¬ (a+b)/2 ≤ T (X₁ z) := hz.1
        have hb : ¬ θ₁ z < b := hz.2
        exact le_trans (by linarith [lt_of_not_ge ha, le_of_not_gt hb] : δ ≤ -(T (X₁ z) - θ₁ z)) (neg_le_abs _))
  calc
    _ ≤ ENNReal.ofReal δ * (P (X₀ ⁻¹' A) + Q (X₁ ⁻¹' Aᶜ)) := mul_le_mul_of_nonneg_left (he A hA) zero_le
    _ = _ := mul_add _ _ _
    _ ≤ _ := add_le_add h₀ h₁


/-- Apply the two-point test directly to the original minimax functional, for
four specified admissible input laws and arbitrary (unequal) sample sizes. -/
theorem minimaxRisk_ge_of_testing (d n m : ℕ) (p b : ℝ)
    (μ₀ ν₀ μ₁ ν₁ : ProbabilityMeasure (Point d))
    (hμ₀ : criticalMoment p μ₀ ≤ ENNReal.ofReal b)
    (hν₀ : criticalMoment p ν₀ ≤ ENNReal.ofReal b)
    (hμ₁ : criticalMoment p μ₁ ≤ ENNReal.ofReal b)
    (hν₁ : criticalMoment p ν₁ ≤ ENNReal.ofReal b)
    {δ : ℝ} (hg : 2 * δ ≤ (slicedPower p μ₁ ν₁).toReal - (slicedPower p μ₀ ν₀).toReal)
    {e : ℝ≥0∞} (he : ∀ E : Set (Sample d n m), MeasurableSet E →
      e ≤ max ((sampleLaw n m μ₀ ν₀) E) ((sampleLaw n m μ₁ ν₁) Eᶜ)) :
    ENNReal.ofReal δ * e ≤ minimaxRisk d n m p b := by
  unfold minimaxRisk
  apply le_iInf
  intro T
  have h := twoPointAbsoluteLoss (sampleLaw n m μ₀ ν₀) (sampleLaw n m μ₁ ν₁)
    hg he T.val T.property
  apply h.trans
  apply max_le
  · apply le_iSup_of_le ⟨μ₀,hμ₀⟩
    exact le_iSup_of_le ⟨ν₀,hν₀⟩ le_rfl
  · apply le_iSup_of_le ⟨μ₁,hμ₁⟩
    exact le_iSup_of_le ⟨ν₁,hν₁⟩ le_rfl


end OMA.S_arxiv_2610_12740

end

section

/-!
Poisson identities for the critical Wasserstein proof. The second moment
is taken under the actual product of two balanced Poisson count laws.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace CriticalSliced.PoissonBlock

theorem integral_power (r : ℝ≥0) (x : ℝ) :
    ∫ n : ℕ, x ^ n ∂poissonMeasure r = Real.exp ((r : ℝ) * (x - 1)) := by
  rw [integral_poissonMeasure]
  calc
    _ = ∑' n : ℕ, Real.exp (-(r : ℝ)) * (((r : ℝ) * x)^n / n.factorial) := by
      congr 1
      funext n
      simp only [smul_eq_mul, mul_pow]
      ring
    _ = Real.exp (-(r : ℝ)) * Real.exp ((r : ℝ) * x) := by
      rw [tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * x)).tsum_eq,
        ← Real.exp_eq_exp_ℝ]
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- The mass ratio for balanced Poisson means r,r perturbed to r(1+u),r(1-u). -/
def likelihood (u : ℝ) (z : ℕ × ℕ) : ℝ := (1+u)^z.1 * (1-u)^z.2

theorem likelihood_mass (r rp rm : ℝ≥0) (u : ℝ) (i j : ℕ)
    (hp : (rp : ℝ) = (r : ℝ)*(1+u)) (hm : (rm : ℝ) = (r : ℝ)*(1-u)) :
    (poissonMeasure rp).real {i} * (poissonMeasure rm).real {j} =
      (poissonMeasure r).real {i} * (poissonMeasure r).real {j} * likelihood u (i,j) := by
  simp only [poissonMeasure_real_singleton, likelihood, hp, hm, mul_pow]
  have h : Real.exp (-((r:ℝ)*(1+u))) * Real.exp (-((r:ℝ)*(1-u))) =
      Real.exp (-(r:ℝ)) * Real.exp (-(r:ℝ)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  linear_combination ((r:ℝ)^i * (1+u)^i * (r:ℝ)^j * (1-u)^j /
    ((i.factorial:ℝ) * j.factorial)) * h

theorem likelihood_inner (r : ℝ≥0) (u v : ℝ) :
    ∫ z, likelihood u z * likelihood v z ∂(poissonMeasure r).prod (poissonMeasure r) =
      Real.exp (2 * (r:ℝ) * u * v) := by
  calc
    _ = ∫ z : ℕ × ℕ, (((1+u)*(1+v))^z.1) * (((1-u)*(1-v))^z.2)
        ∂(poissonMeasure r).prod (poissonMeasure r) := by
      apply integral_congr_ae
      filter_upwards with z
      simp only [likelihood, mul_pow]; ring
    _ = _ := by
      rw [integral_prod_mul, integral_power, integral_power, ← Real.exp_add]
      congr 1; ring

/-- Complex Poisson generating function, including the frequencies used in
the positive-part estimator. -/
theorem integral_power_complex (r : ℝ≥0) (z : ℂ) :
    ∫ n : ℕ, z ^ n ∂poissonMeasure r = Complex.exp ((r : ℂ) * (z - 1)) := by
  rw [integral_poissonMeasure]
  calc
    _ = ∑' n : ℕ, (Real.exp (-(r : ℝ)) : ℂ) * (((r : ℂ) * z)^n / n.factorial) := by
      congr 1
      funext n
      rw [Complex.real_smul]
      push_cast
      rw [mul_pow]
      ring
    _ = (Real.exp (-(r : ℝ)) : ℂ) * Complex.exp ((r : ℂ) * z) := by
      rw [tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp ((r : ℂ) * z)).tsum_eq,
        ← Complex.exp_eq_exp_ℂ]
    _ = _ := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      push_cast
      congr 1
      ring

theorem fourier_unbiased (r s : ℝ≥0) (t : ℝ) :
    ∫ z : ℕ × ℕ, (1 + Complex.I * (t : ℂ))^z.1 *
      (1 - Complex.I * (t : ℂ))^z.2 ∂(poissonMeasure r).prod (poissonMeasure s) =
      Complex.exp (Complex.I * t * ((r : ℂ) - (s : ℂ))) := by
  rw [integral_prod_mul, integral_power_complex, integral_power_complex, ← Complex.exp_add]
  congr 1
  ring

end CriticalSliced.PoissonBlock

end

section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace CriticalSliced.PoissonBlock

/-- Exact uncentered second moment of the unbiased Poisson Fourier estimator. -/
theorem fourier_second_moment (r s : ℝ≥0) (t : ℝ) :
    (∫ z : ℕ × ℕ, Complex.normSq ((1 + Complex.I * (t : ℂ))^z.1 *
      (1 - Complex.I * (t : ℂ))^z.2) ∂(poissonMeasure r).prod (poissonMeasure s)) =
      Real.exp (((r : ℝ) + s) * t^2) := by
  have hplus : Complex.normSq (1 + Complex.I * (t : ℂ)) = 1+t^2 := by
    simp [Complex.normSq_apply, pow_two]
  have hminus : Complex.normSq (1 - Complex.I * (t : ℂ)) = 1+t^2 := by
    simp [Complex.normSq_apply, pow_two]
  simp only [map_mul, map_pow, hplus, hminus]
  rw [integral_prod_mul, integral_power, integral_power, ← Real.exp_add]
  congr 1
  ring

end CriticalSliced.PoissonBlock

end

section

/-!
Moment cancellation in the exponential kernel used in the Poisson block
lower bound. The signed weights may be the difference of two discrete priors.
-/

namespace CriticalSliced.PoissonBlock

theorem expKernel_series {ι : Type*} (s : Finset ι) (w u : ι → ℝ) (h : ℝ) :
    HasSum (fun n : ℕ => h^n / n.factorial * (∑ i ∈ s, w i * u i ^ n)^2)
      (∑ i ∈ s, ∑ j ∈ s, w i * w j * Real.exp (h*u i*u j)) := by
  have term (i j : ι) :
      HasSum (fun n : ℕ => (w i * w j) * ((h*u i*u j)^n / n.factorial))
        (w i * w j * Real.exp (h*u i*u j)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (h*u i*u j : ℝ)).mul_left (w i*w j)
  let coeff (i j : ι) (n : ℕ) : ℝ := (w i*w j) * ((h*u i*u j)^n / n.factorial)
  let total (i j : ι) : ℝ := w i*w j*Real.exp (h*u i*u j)
  have row (i : ι) : HasSum (fun n => ∑ j ∈ s, coeff i j n) (∑ j ∈ s, total i j) :=
    hasSum_sum (f := coeff i) (a := total i) (s := s) (fun j _ => term i j)
  have both : HasSum (fun n => ∑ i ∈ s, ∑ j ∈ s, coeff i j n)
      (∑ i ∈ s, ∑ j ∈ s, total i j) :=
    hasSum_sum (f := fun i n => ∑ j ∈ s, coeff i j n)
      (a := fun i => ∑ j ∈ s, total i j) (s := s) (fun i _ => row i)
  apply both.congr_fun
  intro n
  dsimp only [coeff]
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum, mul_pow]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem expKernel_matching_moments {ι : Type*} (s : Finset ι) (w u : ι → ℝ)
    (h : ℝ) (K : ℕ) (matched : ∀ n ≤ K, ∑ i ∈ s, w i * u i ^ n = 0) :
    (∑ i ∈ s, ∑ j ∈ s, w i * w j * Real.exp (h*u i*u j)) =
      ∑' n : ℕ, if K < n then h^n / n.factorial * (∑ i ∈ s, w i * u i ^ n)^2
        else 0 := by
  rw [← (expKernel_series s w u h).tsum_eq]
  congr 1
  funext n
  by_cases H : K < n
  · simp [H]
  · simp [H, matched n (Nat.le_of_not_gt H)]

/-- Exponential tilting of the tail of the kernel expansion. Taking a fixed
z>1 and h proportional to K/64 gives exponentially small indistinguishability. -/
theorem expKernel_tilt_bound {ι : Type*} (s : Finset ι) (w u : ι → ℝ)
    {h z : ℝ} (hh : 0 ≤ h) (hz : 1 ≤ z) (K : ℕ)
    (matched : ∀ n ≤ K, ∑ i ∈ s, w i * u i ^ n = 0)
    (bounded : ∀ n, |∑ i ∈ s, w i * u i ^ n| ≤ 2) :
    z^K * (∑ i ∈ s, ∑ j ∈ s, w i*w j*Real.exp (h*u i*u j)) ≤
      4 * Real.exp (z*h) := by
  have lhs := (expKernel_series s w u h).mul_left (z^K)
  have rhs := (NormedSpace.expSeries_div_hasSum_exp (z*h)).mul_left (4 : ℝ)
  rw [← Real.exp_eq_exp_ℝ] at rhs
  apply hasSum_le _ lhs rhs
  intro n
  have hz0 : 0 ≤ z := le_trans zero_le_one hz
  by_cases hn : n ≤ K
  · simp [matched n hn]
    positivity
  · have hpow := pow_le_pow_right₀ hz (Nat.le_of_not_ge hn)
    have habs := abs_le.mp (bounded n)
    have hsquare : (∑ i ∈ s, w i*u i^n)^2 ≤ (4:ℝ) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr habs.2) (show 0 ≤ (∑ i ∈ s, w i*u i^n) + 2 by linarith [habs.1])]
    have hmul := mul_le_mul hpow hsquare (sq_nonneg _) (pow_nonneg hz0 n)
    calc
      _ = (z^K * (∑ i ∈ s, w i * u i^n)^2) * (h^n / n.factorial) := by ring
      _ ≤ (z^n * 4) * (h^n / n.factorial) := mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = _ := by rw [mul_pow]; ring

end CriticalSliced.PoissonBlock

end

section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace CriticalSliced.PoissonBlock

private theorem power_integrable (r : ℝ≥0) (x : ℝ) :
    Integrable (fun n : ℕ => x^n) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  have hs := ((NormedSpace.expSeries_div_hasSum_exp ((r:ℝ)*|x|)).mul_left
    (Real.exp (-(r:ℝ)))).summable
  apply hs.congr
  intro n
  simp only [Real.norm_eq_abs, abs_pow, mul_pow]
  ring

private theorem cross_integrable (r : ℝ≥0) (u v : ℝ) :
    Integrable (fun z => likelihood u z * likelihood v z)
      ((poissonMeasure r).prod (poissonMeasure r)) := by
  apply ((power_integrable r ((1+u)*(1+v))).mul_prod
    (power_integrable r ((1-u)*(1-v)))).congr
  filter_upwards with z
  simp [likelihood, mul_pow]
  ring

/-- Squared L² discrepancy of a signed finite Poisson mixture, before moment matching. -/
theorem mixture_square {ι : Type*} (s : Finset ι) (w u : ι → ℝ) (r : ℝ≥0) :
    (∫ z, (∑ i ∈ s, w i * likelihood (u i) z)^2
      ∂(poissonMeasure r).prod (poissonMeasure r)) =
      ∑ i ∈ s, ∑ j ∈ s, w i*w j * Real.exp (2*(r:ℝ)*u i*u j) := by
  let F (i j : ι) (z : ℕ × ℕ) := (w i*w j) * (likelihood (u i) z * likelihood (u j) z)
  have hF i j : Integrable (F i j) ((poissonMeasure r).prod (poissonMeasure r)) :=
    (cross_integrable r (u i) (u j)).const_mul _
  calc
    _ = ∫ z, ∑ i ∈ s, ∑ j ∈ s, F i j z ∂(poissonMeasure r).prod (poissonMeasure r) := by
      apply integral_congr_ae
      filter_upwards with z
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum, F]
      apply Finset.sum_congr rfl; intro i hi
      apply Finset.sum_congr rfl; intro j hj
      ring
    _ = _ := by
      rw [integral_finsetSum s (fun i _ => integrable_finsetSum s (fun j _ => hF i j))]
      apply Finset.sum_congr rfl; intro i hi
      rw [integral_finsetSum s (fun j _ => hF i j)]
      apply Finset.sum_congr rfl; intro j hj
      simp only [F, integral_const_mul, likelihood_inner]

/-- Uniform exponentially tilted L² bound for two finite priors on [-1,1]
whose signed difference w has total variation mass at most 2 and matches
moments through order K. The count law is the balanced Poisson pair. -/
theorem matchedMixture_L2_bound {ι : Type*} (s : Finset ι) (w u : ι → ℝ)
    (r : ℝ≥0) (K : ℕ) (z : ℝ) (hz : 1 ≤ z)
    (hU : ∀ i ∈ s, |u i| ≤ 1) (hW : ∑ i ∈ s, |w i| ≤ 2)
    (matched : ∀ n ≤ K, ∑ i ∈ s, w i * u i^n = 0) :
    z^K * (∫ a, (∑ i ∈ s, w i * likelihood (u i) a)^2
      ∂(poissonMeasure r).prod (poissonMeasure r)) ≤ 4 * Real.exp (z*(2*(r:ℝ))) := by
  rw [mixture_square]
  apply expKernel_tilt_bound s w u (by positivity) hz K matched
  intro n
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply le_trans _ hW
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul, abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (hU i hi))

/-- In a populated block the perturbation amplitude shrinks with the baseline
mean. Its square enters the exponential rate while the priors stay on [-1,1]. -/
theorem scaledMixture_L2_bound {ι : Type*} (s : Finset ι) (w u : ι → ℝ)
    (r : ℝ≥0) (a : ℝ) (K : ℕ) {z : ℝ} (hz : 1 ≤ z)
    (hU : ∀ i ∈ s, |u i| ≤ 1) (hW : ∑ i ∈ s, |w i| ≤ 2)
    (matched : ∀ n ≤ K, ∑ i ∈ s, w i * u i^n = 0) :
    z^K * (∫ b, (∑ i ∈ s, w i * likelihood (a*u i) b)^2
      ∂(poissonMeasure r).prod (poissonMeasure r)) ≤ 4*Real.exp (z*(2*(r:ℝ)*a^2)) := by
  rw [mixture_square s w (fun i => a*u i)]
  have exponent i j : 2*(r:ℝ)*(a*u i)*(a*u j) = (2*(r:ℝ)*a^2)*u i*u j := by ring
  simp only [exponent]
  apply expKernel_tilt_bound s w u (by positivity) hz K matched
  intro n
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply le_trans _ hW
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul, abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (hU i hi))

/-- Exponential indistinguishability at the block calibration 2 r a² = K/64. -/
theorem criticalBlock_L2_bound {ι : Type*} (s : Finset ι) (w u : ι → ℝ)
    (r : ℝ≥0) (a : ℝ) (K : ℕ) (hscale : 2*(r:ℝ)*a^2 = (K:ℝ)/64)
    (hU : ∀ i ∈ s, |u i| ≤ 1) (hW : ∑ i ∈ s, |w i| ≤ 2)
    (matched : ∀ n ≤ K, ∑ i ∈ s, w i * u i^n = 0) :
    (∫ b, (∑ i ∈ s, w i * likelihood (a*u i) b)^2
      ∂(poissonMeasure r).prod (poissonMeasure r)) ≤
      4 * (Real.exp (1/8) / 8)^K := by
  have h := scaledMixture_L2_bound s w u r a K (z := 8) (by norm_num) hU hW matched
  rw [hscale, show (8:ℝ)*((K:ℝ)/64) = (K:ℝ)*(1/8) by ring, Real.exp_nat_mul] at h
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  simpa [mul_comm] using h

end CriticalSliced.PoissonBlock

end

section

/-! A critical tail integral for the upper bound of the powered sliced Wasserstein
minimax problem (arXiv:2610.12740). The logarithm comes from integrating dt/t,
and the second factor is the actual 2p-th moment of the observation under μ. -/

open MeasureTheory Set
open scoped ENNReal Interval

namespace TranCritical

private theorem inverseWindow (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    (∫⁻ t in Ioc a b, ENNReal.ofReal t⁻¹) = ENNReal.ofReal (Real.log (b / a)) := by
  have hb := ha.trans_le hab
  have hi : IntervalIntegrable (fun t : ℝ => t⁻¹) volume a b :=
    intervalIntegrable_inv_iff.mpr (Or.inr (notMem_uIcc_of_lt ha hb))
  have hi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hi
  have hn : 0 ≤ᵐ[volume.restrict (Ioc a b)] (fun t : ℝ => t⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact inv_nonneg.mpr (ha.trans ht.1).le
  rw [← ofReal_integral_eq_lintegral_ofReal hi' hn,
    ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha hb]

/-- The sharp square-root logarithmic window estimate for any nonnegative
random variable on any measure space. Neither bounded support nor a density
is required, and infinite moments are interpreted in the extended nonnegative reals. -/
theorem criticalTail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {X : Ω → ℝ} (hX : AEMeasurable X μ) (hX0 : 0 ≤ᵐ[μ] X)
    {p a b : ℝ} (hp : 0 < p) (ha : 0 < a) (hab : a ≤ b) :
    (∫⁻ t in Ioc a b, ENNReal.ofReal (t ^ (p - 1)) *
      (μ {ω | t < X ω}) ^ (1 / 2 : ℝ)) ≤
      (ENNReal.ofReal (Real.log (b / a))) ^ (1 / 2 : ℝ) *
      ((∫⁻ ω, ENNReal.ofReal ((X ω) ^ (2 * p)) ∂μ) /
        ENNReal.ofReal (2 * p)) ^ (1 / 2 : ℝ) := by
  let T : ℝ → ℝ≥0∞ := fun t => μ {ω | t < X ω}
  let w : ℝ → ℝ≥0∞ := fun t => T t * ENNReal.ofReal (t ^ (2 * p - 1))
  have hT : Antitone T := fun _ _ h => measure_mono fun _ hz => lt_of_le_of_lt h hz
  have hw : Measurable w := hT.measurable.mul (by fun_prop)
  let u : ℝ → ℝ≥0∞ := fun t => (ENNReal.ofReal t⁻¹) ^ (1 / 2 : ℝ)
  let v : ℝ → ℝ≥0∞ := fun t => (w t) ^ (1 / 2 : ℝ)
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioc a b))
    Real.HolderConjugate.two_two (f := u) (g := v)
    (by dsimp [u]; fun_prop) (hw.pow_const _).aemeasurable
  have halfsq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x := by
    rw [← ENNReal.rpow_mul]; norm_num
  simp only [Pi.mul_apply, u, v, halfsq] at hCS
  rw [inverseWindow a b ha hab] at hCS
  have hpoint : (fun t : ℝ => ENNReal.ofReal (t ^ (p - 1)) * (T t) ^ (1 / 2 : ℝ))
      =ᵐ[volume.restrict (Ioc a b)] fun t =>
      (ENNReal.ofReal t⁻¹) ^ (1 / 2 : ℝ) * (w t) ^ (1 / 2 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 := ha.trans ht.1
    have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have he : (t⁻¹) ^ (1 / 2 : ℝ) * (t ^ (2 * p - 1)) ^ (1 / 2 : ℝ) = t ^ (p - 1) := by
      rw [← Real.rpow_neg_one t, ← Real.rpow_mul ht0.le, ← Real.rpow_mul ht0.le,
        ← Real.rpow_add ht0]
      congr 1
      ring
    dsimp only [w]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hhalf,
      ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr ht0.le) hhalf,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg ht0.le _) hhalf]
    have he' := congrArg ENNReal.ofReal he
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr ht0.le) _)] at he'
    rw [← he']
    ac_rfl
  have hrestrict : (∫⁻ t in Ioc a b, w t) ≤ ∫⁻ t in Ioi 0, w t :=
    lintegral_mono_set fun _ ht => ha.trans ht.1
  have h2p : 0 < 2 * p := by positivity
  have hmoment : (∫⁻ t in Ioi 0, w t) =
      (∫⁻ ω, ENNReal.ofReal (X ω ^ (2 * p)) ∂μ) / ENNReal.ofReal (2 * p) := by
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ hX0 hX h2p, mul_comm,
      ENNReal.mul_div_cancel_right (ENNReal.ofReal_ne_zero_iff.mpr h2p) ENNReal.ofReal_ne_top]
  calc
    _ = _ := lintegral_congr_ae hpoint
    _ ≤ _ := hCS
    _ ≤ _ := by
      have h := ENNReal.rpow_le_rpow (hrestrict.trans_eq hmoment)
        (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      exact mul_le_mul_of_nonneg_left h zero_le



/-- The tail past any positive cutoff costs at most the 2p-th moment divided
by 2p times the p-th power of the cutoff. The result holds for general measures. -/
theorem outerTail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {X : Ω → ℝ} (hX : AEMeasurable X μ) (hX0 : 0 ≤ᵐ[μ] X)
    {p R : ℝ} (hp : 0 < p) (hR : 0 < R) :
    ENNReal.ofReal (R ^ p) *
      (∫⁻ t in Ioi R, μ {ω | t < X ω} * ENNReal.ofReal (t ^ (p - 1))) ≤
      (∫⁻ ω, ENNReal.ofReal ((X ω) ^ (2 * p)) ∂μ) / ENNReal.ofReal (2 * p) := by
  have h2p : 0 < 2 * p := by positivity
  have hmoment : (∫⁻ t in Ioi 0, μ {ω | t < X ω} * ENNReal.ofReal (t ^ (2 * p - 1))) =
      (∫⁻ ω, ENNReal.ofReal (X ω ^ (2 * p)) ∂μ) / ENNReal.ofReal (2 * p) := by
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ hX0 hX h2p, mul_comm (ENNReal.ofReal (2 * p)),
      ENNReal.mul_div_cancel_right (ENNReal.ofReal_ne_zero_iff.mpr h2p) ENNReal.ofReal_ne_top]
  rw [← hmoment, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply le_trans _ (lintegral_mono_set (Ioi_subset_Ioi hR.le))
  apply setLIntegral_mono' measurableSet_Ioi
  intro t ht
  have ht0 := hR.trans ht
  have hweight : R ^ p * t ^ (p - 1) ≤ t ^ (2 * p - 1) := by
    calc
      _ ≤ t ^ p * t ^ (p - 1) := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hR.le ht.le hp.le) (Real.rpow_nonneg ht0.le _)
      _ = _ := by rw [← Real.rpow_add ht0]; congr 1; ring
  rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hweight) zero_le

private theorem powerWindow {p b : ℝ} (hp : 0 < p) (hb : 0 ≤ b) :
    (∫⁻ t in Ioc 0 b, ENNReal.ofReal (t ^ (p - 1))) = ENNReal.ofReal (b ^ p / p) := by
  have hex : -1 < p - 1 := by linarith
  have hi : IntervalIntegrable (fun t : ℝ => t ^ (p - 1)) volume 0 b :=
    intervalIntegral.intervalIntegrable_rpow' hex
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 b)] (fun t : ℝ => t ^ (p - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg ht.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp hi) hn,
    ← intervalIntegral.integral_of_le hb, integral_rpow (Or.inl hex)]
  simp [sub_add_cancel, Real.zero_rpow hp.ne']

/-- Integrate the tapered scalar bias bound over the outer threshold. A, D and B represent
respectively the coefficient of the square-root tail, the additive error floor, and the
far-tail coefficient. Neither the cutoff nor the split at a enters the scalar hypothesis. -/
theorem integratedBias {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : AEMeasurable X μ) (hX0 : 0 ≤ᵐ[μ] X)
    {p a R : ℝ} (hp : 0 < p) (ha : 0 < a) (haR : a ≤ R)
    (A D B : ℝ≥0∞) (e : ℝ → ℝ≥0∞)
    (he : ∀ t > 0, e t ≤ min (A * (μ {ω | t < X ω}) ^ (1 / 2 : ℝ) + D)
      (B * μ {ω | t < X ω})) :
    let S := (∫⁻ ω, ENNReal.ofReal ((X ω) ^ (2 * p)) ∂μ) / ENNReal.ofReal (2 * p)
    (∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (p - 1)) * e t) ≤
      A * (ENNReal.ofReal (a ^ p / p) +
        (ENNReal.ofReal (Real.log (R / a))) ^ (1 / 2 : ℝ) * S ^ (1 / 2 : ℝ)) +
      D * ENNReal.ofReal (R ^ p / p) + B * (S / ENNReal.ofReal (R ^ p)) := by
  dsimp only
  let T : ℝ → ℝ≥0∞ := fun t => μ {ω | t < X ω}
  let w : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (t ^ (p - 1))
  let S := (∫⁻ ω, ENNReal.ofReal ((X ω) ^ (2 * p)) ∂μ) / ENNReal.ofReal (2 * p)
  let h : ℝ → ℝ≥0∞ := fun t => w t * (T t) ^ (1 / 2 : ℝ)
  have hw : Measurable w := by dsimp [w]; fun_prop
  have hT : Antitone T := fun _ _ hle => measure_mono fun _ hz => lt_of_le_of_lt hle hz
  have hh : Measurable h := hw.mul (hT.measurable.pow_const _)
  have hR := ha.trans_le haR
  have hnear : (∫⁻ t in Ioc 0 a, h t) ≤ ENNReal.ofReal (a ^ p / p) := by
    rw [← powerWindow hp ha.le]
    apply lintegral_mono
    intro t
    have hT1 : T t ≤ 1 := prob_le_one
    have ht' : (T t) ^ (1 / 2 : ℝ) ≤ 1 := by
      simpa using (ENNReal.rpow_le_rpow hT1 (show (0:ℝ) ≤ 1 / 2 by norm_num))
    exact (mul_le_mul_of_nonneg_left ht' zero_le).trans_eq (mul_one _)
  have hwhole : (∫⁻ t in Ioc 0 R, h t) ≤ ENNReal.ofReal (a ^ p / p) +
      (ENNReal.ofReal (Real.log (R / a))) ^ (1 / 2 : ℝ) * S ^ (1 / 2 : ℝ) := by
    rw [← Ioc_union_Ioc_eq_Ioc ha.le haR, lintegral_union measurableSet_Ioc
      (Ioc_disjoint_Ioc_of_le le_rfl)]
    exact add_le_add hnear (criticalTail μ hX hX0 hp ha haR)
  have hsmall : (∫⁻ t in Ioc 0 R, w t * e t) ≤
      A * (ENNReal.ofReal (a ^ p / p) +
      (ENNReal.ofReal (Real.log (R / a))) ^ (1 / 2 : ℝ) * S ^ (1 / 2 : ℝ)) +
      D * ENNReal.ofReal (R ^ p / p) := by
    calc
      _ ≤ ∫⁻ t in Ioc 0 R, (A * h t + D * w t) := by
        apply setLIntegral_mono' measurableSet_Ioc
        intro t ht
        calc
          w t * e t ≤ w t * (A * (T t) ^ (1 / 2 : ℝ) + D) :=
            mul_le_mul_of_nonneg_left ((he t ht.1).trans (min_le_left _ _)) zero_le
          _ = _ := by dsimp [h]; rw [mul_add]; ac_rfl
      _ = A * (∫⁻ t in Ioc 0 R, h t) + D * ENNReal.ofReal (R ^ p / p) := by
        have hwR : (∫⁻ t in Ioc 0 R, w t) = ENNReal.ofReal (R ^ p / p) := powerWindow hp hR.le
        rw [lintegral_add_left (f := fun t => A * h t) (measurable_const.mul hh)
          (fun t => D * w t), lintegral_const_mul A hh, lintegral_const_mul D hw, hwR]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hwhole zero_le) le_rfl
  have htail : (∫⁻ t in Ioi R, T t * w t) ≤ S / ENNReal.ofReal (R ^ p) := by
    apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hR _)))
      (Or.inl ENNReal.ofReal_ne_top)).mpr
    rw [mul_comm]
    exact outerTail μ hX hX0 hp hR
  have hlarge : (∫⁻ t in Ioi R, w t * e t) ≤ B * (S / ENNReal.ofReal (R ^ p)) := by
    calc
      _ ≤ ∫⁻ t in Ioi R, B * (T t * w t) := by
        apply setLIntegral_mono' measurableSet_Ioi
        intro t ht
        calc
          w t * e t ≤ w t * (B * T t) := mul_le_mul_of_nonneg_left
            ((he t (hR.trans ht)).trans (min_le_right _ _)) zero_le
          _ = _ := by ac_rfl
      _ = _ := lintegral_const_mul B (hT.measurable.mul hw)
      _ ≤ _ := mul_le_mul_of_nonneg_left htail zero_le
  rw [← Ioc_union_Ioi_eq_Ioi hR.le, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  exact add_le_add hsmall hlarge

end TranCritical

end

section

/-! Real-power layers for one-dimensional transport and the crossing probability
under an increasing coupling, including measures with atoms. -/

open MeasureTheory Set
open scoped Interval ENNReal

namespace TranLayer

/-- The exponent can be negative. Its being strictly above -1 suffices even
at the endpoint at which the base vanishes. -/
theorem layerInner {p : ℝ} (hp : 1 < p) (b x : ℝ) :
    (∫ y in x..b, (y-x) ^ (p-2)) = (b-x)^(p-1) / (p-1) := by
  rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ => t ^ (p-2)) x,
    sub_self, integral_rpow (Or.inl (by linarith : -1 < p-2)),
    show p-2+1 = p-1 by ring, Real.zero_rpow (by linarith : p-1 ≠ 0), sub_zero]

/-- The triangular layer integral for ordered endpoints evaluates to their
real pth power distance. The stated oriented identity works for all endpoints. -/
theorem triangularLayer {p : ℝ} (hp : 1 < p) (a b : ℝ) :
    p*(p-1)*(∫ x in a..b, ∫ y in x..b, (y-x)^(p-2)) = (b-a)^p := by
  simp_rw [layerInner hp]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_comp_sub_left (fun t : ℝ => t^(p-1)) b,
    sub_self, integral_rpow (Or.inl (by linarith : -1 < p-1)),
    show p-1+1 = p by ring, Real.zero_rpow (by linarith : p ≠ 0), sub_zero]
  field_simp [show p-1 ≠ 0 by linarith, show p ≠ 0 by linarith]

/-- Samplewise cost of any coupled real pair, independent of orientation. -/
theorem costLayer {p : ℝ} (hp : 1 < p) (s t : ℝ) :
    p*(p-1)*(∫ x in min s t..max s t, ∫ y in x..max s t, (y-x)^(p-2)) =
      |s-t|^p := by
  rw [triangularLayer hp, max_sub_min_eq_abs, abs_sub_comm t s]

/-- Crossing of monotone real observables on a common linearly ordered
probability space equals the positive part of the difference of their CDFs. -/
theorem crossingHinge {Ω : Type*} [LinearOrder Ω] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {X Y : Ω → ℝ}
    (hX : Monotone X) (hY : Monotone Y) (mY : Measurable Y) (x y : ℝ) :
    μ.real {ω | X ω ≤ x ∧ y < Y ω} =
      max (μ.real {ω | X ω ≤ x} - μ.real {ω | Y ω ≤ y}) 0 := by
  let A : Set Ω := {ω | X ω ≤ x}
  let B : Set Ω := {ω | Y ω ≤ y}
  have hcross : {ω | X ω ≤ x ∧ y < Y ω} = A \ B := by
    ext ω
    simp [A, B, not_le]
  have hmeas : MeasurableSet B := measurableSet_le mY measurable_const
  rw [hcross]
  change μ.real (A \ B) = max (μ.real A - μ.real B) 0
  by_cases hAB : A ⊆ B
  · rw [sdiff_eq_empty.mpr hAB, measureReal_empty,
      max_eq_right (sub_nonpos.mpr (measureReal_mono hAB))]
  · have hBA : B ⊆ A := by
      obtain ⟨s, hsA, hsB⟩ := Set.not_subset.mp hAB
      intro t htB
      rcases le_total t s with hts | hst
      · exact (hX hts).trans hsA
      · exact (hsB ((hY hst).trans htB)).elim
    rw [measureReal_sdiff hBA hmeas, max_eq_left (sub_nonneg.mpr (measureReal_mono hBA))]

private theorem lintegralIco_interval {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) (hf₀ : ∀ t ∈ Ioc a b, 0 ≤ f t) :
    (∫⁻ t in Ico a b, ENNReal.ofReal (f t)) = ENNReal.ofReal (∫ t in a..b, f t) := by
  rw [restrict_Ico_eq_restrict_Ioc, intervalIntegral.integral_of_le hab]
  apply (ofReal_integral_eq_lintegral_ofReal hf.1 ?_).symm
  exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht => hf₀ t ht

/-- The nonnegative version used by Tonelli, with the half-open conventions
giving the exact CDF crossing event at atoms. -/
theorem nonnegativeTriangle {p : ℝ} (hp : 1 < p) {a b : ℝ} (hab : a ≤ b) :
    (∫⁻ x in Ico a b, ∫⁻ y in Ico x b, ENNReal.ofReal ((y-x)^(p-2))) =
      ENNReal.ofReal ((b-a)^p / (p*(p-1))) := by
  have hinner (x : ℝ) (hx : x ≤ b) :
      (∫⁻ y in Ico x b, ENNReal.ofReal ((y-x)^(p-2))) =
      ENNReal.ofReal ((b-x)^(p-1)/(p-1)) := by
    rw [← layerInner hp b x]
    apply lintegralIco_interval hx
    · have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b-x)
          (by linarith : -1 < p-2)).comp_sub_right x
      simpa using h
    · intro t ht
      exact Real.rpow_nonneg (sub_nonneg.mpr ht.1.le) _
  calc
    _ = ∫⁻ x in Ico a b, ENNReal.ofReal ((b-x)^(p-1)/(p-1)) :=
      setLIntegral_congr_fun measurableSet_Ico fun x hx => hinner x hx.2.le
    _ = ENNReal.ofReal (∫ x in a..b, (b-x)^(p-1)/(p-1)) := by
      apply lintegralIco_interval hab
      · apply IntervalIntegrable.div_const
        have h := (intervalIntegral.intervalIntegrable_rpow' (a := b-a) (b := 0)
          (by linarith : -1 < p-1)).comp_sub_left b
        simpa using h
      · intro t ht
        exact div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _) (by linarith)
    _ = _ := by
      congr 1
      rw [eq_div_iff (mul_ne_zero (by linarith) (by linarith)), mul_comm]
      simpa only [layerInner hp] using triangularLayer hp a b

/-- The measure-valued kernel contributed by one directed transport segment. -/
noncomputable def segment (p s t : ℝ) (z : ℝ × ℝ) : ℝ≥0∞ :=
  if s ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 < t then ENNReal.ofReal ((z.2-z.1)^(p-2)) else 0

private theorem measurableSegment {Ω : Type*} [MeasurableSpace Ω] {s t : Ω → ℝ}
    (hs : Measurable s) (ht : Measurable t) (p : ℝ) :
    Measurable (fun q : Ω × (ℝ × ℝ) => segment p (s q.1) (t q.1) q.2) := by
  unfold segment
  apply Measurable.ite
  · exact (measurableSet_le (hs.comp measurable_fst) (measurable_fst.comp measurable_snd)).inter
      ((measurableSet_le (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)).inter
      (measurableSet_lt (measurable_snd.comp measurable_snd) (ht.comp measurable_fst)))
  · fun_prop
  · exact measurable_const

/-- Product-measure form of a single directed transport segment. -/
theorem segmentIntegral {p : ℝ} (hp : 1 < p) (s t : ℝ) :
    (∫⁻ z, segment p s t z ∂(volume.prod volume)) =
      ENNReal.ofReal ((max (t-s) 0)^p / (p*(p-1))) := by
  have hm : Measurable (segment p s t) := by
    unfold segment
    apply Measurable.ite
    · exact (measurableSet_le measurable_const measurable_fst).inter
        ((measurableSet_le measurable_fst measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_const))
    · fun_prop
    · exact measurable_const
  rw [lintegral_prod _ hm.aemeasurable]
  have hrow (x : ℝ) : (∫⁻ y, segment p s t (x,y)) =
      (Ico s t).indicator (fun x => ∫⁻ y in Ico x t, ENNReal.ofReal ((y-x)^(p-2))) x := by
    by_cases hx : x ∈ Ico s t
    · rw [indicator_of_mem hx, ← lintegral_indicator measurableSet_Ico]
      apply lintegral_congr
      intro y
      simp only [segment, hx.1, true_and, indicator, mem_Ico]
    · rw [indicator_of_notMem hx]
      have hf : ∀ y, segment p s t (x,y) = 0 := by
        intro y
        unfold segment
        apply if_neg
        intro hh
        exact hx ⟨hh.1, hh.2.1.trans_lt hh.2.2⟩
      simp [hf]
  simp_rw [hrow]
  rw [lintegral_indicator measurableSet_Ico]
  by_cases hst : s ≤ t
  · rw [max_eq_left (sub_nonneg.mpr hst), nonnegativeTriangle hp hst]
  · simp [Ico_eq_empty_of_le (le_of_not_ge hst), max_eq_right (sub_nonpos.mpr (le_of_not_ge hst)),
      Real.zero_rpow (show p ≠ 0 by linarith)]

/-- Under a monotone coupling, the expected directed cost divided by p(p-1)
is precisely the integral of the positive part of the corresponding CDF gap.
Everything is nonnegative, so no finite-moment assumption is needed. -/
theorem oneSidedTransport {Ω : Type*} [LinearOrder Ω] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {X Y : Ω → ℝ}
    (hX : Monotone X) (hY : Monotone Y) (mX : Measurable X) (mY : Measurable Y)
    {p : ℝ} (hp : 1 < p) :
    (∫⁻ ω, ENNReal.ofReal ((max (Y ω-X ω) 0)^p / (p*(p-1))) ∂μ) =
      ∫⁻ z : ℝ × ℝ, (if z.1 ≤ z.2 then ENNReal.ofReal ((z.2-z.1)^(p-2)) *
        ENNReal.ofReal (max (μ.real {ω | X ω ≤ z.1} - μ.real {ω | Y ω ≤ z.2}) 0) else 0)
          ∂(volume.prod volume) := by
  simp_rw [← segmentIntegral hp]
  rw [lintegral_lintegral_swap (measurableSegment mX mY p).aemeasurable]
  refine lintegral_congr fun z => ?_
  by_cases hz : z.1 ≤ z.2
  · rw [if_pos hz, ← crossingHinge μ hX hY mY]
    let E := {ω | X ω ≤ z.1 ∧ z.2 < Y ω}
    have hE : MeasurableSet E := (measurableSet_le mX measurable_const).inter
      (measurableSet_lt measurable_const mY)
    have hf (ω : Ω) : segment p (X ω) (Y ω) z =
        E.indicator (fun _ => ENNReal.ofReal ((z.2-z.1)^(p-2))) ω := by
      simp only [segment, hz, true_and, E, indicator, mem_ofPred_eq]
    simp_rw [hf]
    rw [lintegral_indicator_const hE]
    congr 1
    exact (ENNReal.ofReal_toReal (measure_ne_top μ E)).symm
  · simp [segment, hz]

/-- The one-sided hinge density on the half-plane, written in terms of the two
marginal distribution functions. -/
noncomputable def hinge {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : Ω → ℝ) (p : ℝ) (z : ℝ × ℝ) : ℝ≥0∞ :=
  if z.1 ≤ z.2 then ENNReal.ofReal ((z.2-z.1)^(p-2)) *
    ENNReal.ofReal (max (μ.real {ω | X ω ≤ z.1} - μ.real {ω | Y ω ≤ z.2}) 0) else 0

private theorem measurableHinge {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (X Y : Ω → ℝ) (p : ℝ) : Measurable (hinge μ X Y p) := by
  have hcdf (V : Ω → ℝ) : Measurable (fun t : ℝ => μ.real {ω | V ω ≤ t}) := by
    apply Monotone.measurable
    intro a b hab
    exact measureReal_mono fun _ h => h.trans hab
  unfold hinge
  apply Measurable.ite (measurableSet_le measurable_fst measurable_snd) _ measurable_const
  have hk : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal ((z.2-z.1)^(p-2))) := by fun_prop
  have hf : Measurable (fun z : ℝ × ℝ =>
      ENNReal.ofReal (max (μ.real {ω | X ω ≤ z.1} - μ.real {ω | Y ω ≤ z.2}) 0)) :=
    ((((hcdf X).comp measurable_fst).sub ((hcdf Y).comp measurable_snd)).max
      measurable_const).ennreal_ofReal
  exact hk.mul hf

/-- The exact two-hinge cost formula for a monotone coupling, in nonnegative
Lebesgue integrals over the plane. Applying it to a monotone optimal coupling
identifies the left-hand side with the normalized powered Wasserstein distance. -/
theorem monotoneTransportLayer {Ω : Type*} [LinearOrder Ω] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {X Y : Ω → ℝ}
    (hX : Monotone X) (hY : Monotone Y) (mX : Measurable X) (mY : Measurable Y)
    {p : ℝ} (hp : 1 < p) :
    (∫⁻ ω, ENNReal.ofReal (|X ω-Y ω|^p/(p*(p-1))) ∂μ) =
      ∫⁻ z : ℝ × ℝ, hinge μ X Y p z + hinge μ Y X p z ∂(volume.prod volume) := by
  have hcost (s t : ℝ) : ENNReal.ofReal (|s-t|^p/(p*(p-1))) =
      ENNReal.ofReal ((max (t-s) 0)^p/(p*(p-1))) +
      ENNReal.ofReal ((max (s-t) 0)^p/(p*(p-1))) := by
    rcases le_total s t with h | h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
        abs_of_nonpos (sub_nonpos.mpr h), neg_sub,
        Real.zero_rpow (show p ≠ 0 by linarith)]
      simp
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h),
        abs_of_nonneg (sub_nonneg.mpr h), Real.zero_rpow (show p ≠ 0 by linarith)]
      simp
  simp_rw [hcost]
  rw [lintegral_add_left (by fun_prop) _, lintegral_add_left (measurableHinge μ X Y p) _]
  exact congrArg₂ (· + ·) (oneSidedTransport μ hX hY mX mY hp) (oneSidedTransport μ hY hX mY mX hp)

end TranLayer

end

section

open MeasureTheory Set
open scoped ENNReal

namespace TranLayer

/-- The positive CDF gap is a lower bound for the crossing probability of every
coupling, even if neither coordinate is a monotone function of its parameter. -/
theorem crossingLower {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (X Y : Ω → ℝ) (x y : ℝ) :
    max (μ.real {ω | X ω ≤ x} - μ.real {ω | Y ω ≤ y}) 0 ≤
      μ.real {ω | X ω ≤ x ∧ y < Y ω} := by
  have h : {ω | X ω ≤ x ∧ y < Y ω} = {ω | X ω ≤ x} \ {ω | Y ω ≤ y} := by
    ext ω
    simp [not_le]
  rw [h]
  exact max_le (le_measureReal_sdiff (measure_ne_top μ _)) measureReal_nonneg

private theorem measurable_segment_pair {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ}
    (mX : Measurable X) (mY : Measurable Y) (p : ℝ) :
    Measurable (fun q : Ω × (ℝ × ℝ) => segment p (X q.1) (Y q.1) q.2) := by
  unfold segment
  apply Measurable.ite
  · exact (measurableSet_le (mX.comp measurable_fst) (measurable_fst.comp measurable_snd)).inter
      ((measurableSet_le (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)).inter
      (measurableSet_lt (measurable_snd.comp measurable_snd) (mY.comp measurable_fst)))
  · fun_prop
  · exact measurable_const

private theorem oneSidedLower {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {X Y : Ω → ℝ}
    (mX : Measurable X) (mY : Measurable Y) {p : ℝ} (hp : 1 < p) :
    (∫⁻ z : ℝ × ℝ, hinge μ X Y p z ∂(volume.prod volume)) ≤
    (∫⁻ ω, ENNReal.ofReal ((max (Y ω-X ω) 0)^p / (p*(p-1))) ∂μ) := by
  simp_rw [← segmentIntegral hp]
  rw [lintegral_lintegral_swap (measurable_segment_pair mX mY p).aemeasurable]
  refine lintegral_mono fun z => ?_
  by_cases hz : z.1 ≤ z.2
  · simp only [hinge, hz, if_true]
    let E := {ω | X ω ≤ z.1 ∧ z.2 < Y ω}
    have hE : MeasurableSet E := (measurableSet_le mX measurable_const).inter
      (measurableSet_lt measurable_const mY)
    have hf (ω : Ω) : segment p (X ω) (Y ω) z =
        E.indicator (fun _ => ENNReal.ofReal ((z.2-z.1)^(p-2))) ω := by
      simp only [segment, hz, true_and, E, indicator, mem_ofPred_eq]
    simp_rw [hf]
    rw [lintegral_indicator_const hE]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ ENNReal.ofReal (μ.real E) := ENNReal.ofReal_le_ofReal (crossingLower μ X Y z.1 z.2)
      _ = μ E := ENNReal.ofReal_toReal (measure_ne_top μ E)
  · simp [hinge, hz]

private theorem absCost (s t p : ℝ) (hp : 1 < p) : ENNReal.ofReal (|s-t|^p/(p*(p-1))) =
      ENNReal.ofReal ((max (t-s) 0)^p/(p*(p-1))) +
      ENNReal.ofReal ((max (s-t) 0)^p/(p*(p-1))) := by
  rcases le_total s t with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
        abs_of_nonpos (sub_nonpos.mpr h), neg_sub,
        Real.zero_rpow (show p ≠ 0 by linarith)]
    simp
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h),
        abs_of_nonneg (sub_nonneg.mpr h), Real.zero_rpow (show p ≠ 0 by linarith)]
    simp

/-- The summed CDF hinges lower bound the transport cost under every coupling. -/
theorem transportLayerLower {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {X Y : Ω → ℝ}
    (mX : Measurable X) (mY : Measurable Y) {p : ℝ} (hp : 1 < p) :
    (∫⁻ z : ℝ × ℝ, hinge μ X Y p z + hinge μ Y X p z ∂(volume.prod volume)) ≤
      ∫⁻ ω, ENNReal.ofReal (|X ω-Y ω|^p/(p*(p-1))) ∂μ := by
  simp_rw [absCost _ _ _ hp]
  have hcdf (V : Ω → ℝ) : Measurable (fun t : ℝ => μ.real {ω | V ω ≤ t}) := by
    apply Monotone.measurable
    exact fun _ _ hab => measureReal_mono fun _ h => h.trans hab
  have hH : Measurable (hinge μ X Y p) := by
    unfold hinge
    apply Measurable.ite (measurableSet_le measurable_fst measurable_snd) _ measurable_const
    have hk : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal ((z.2-z.1)^(p-2))) := by fun_prop
    have hf : Measurable (fun z : ℝ × ℝ =>
        ENNReal.ofReal (max (μ.real {ω | X ω ≤ z.1} - μ.real {ω | Y ω ≤ z.2}) 0)) :=
      ((((hcdf X).comp measurable_fst).sub ((hcdf Y).comp measurable_snd)).max
        measurable_const).ennreal_ofReal
    exact hk.mul hf
  rw [lintegral_add_left hH _, lintegral_add_left (by fun_prop) _]
  exact add_le_add (oneSidedLower μ mX mY hp) (oneSidedLower μ mY mX hp)

/-- The joint law of increasing observables is optimal among all couplings of
their marginals. This only compares the marginal CDFs and consequently applies
to discrete, mixed, or unbounded marginals. -/
theorem monotoneCouplingOptimal {Ω Ω' : Type*} [LinearOrder Ω] [MeasurableSpace Ω]
    [MeasurableSpace Ω'] (μ : Measure Ω) [IsFiniteMeasure μ] (ν : Measure Ω') [IsFiniteMeasure ν]
    {X Y : Ω → ℝ} {X' Y' : Ω' → ℝ} (hX : Monotone X) (hY : Monotone Y)
    (mX : Measurable X) (mY : Measurable Y) (mX' : Measurable X') (mY' : Measurable Y')
    (lawX : μ.map X = ν.map X') (lawY : μ.map Y = ν.map Y')
    {p : ℝ} (hp : 1 < p) :
    (∫⁻ ω, ENNReal.ofReal (|X ω-Y ω|^p/(p*(p-1))) ∂μ) ≤
      ∫⁻ ω, ENNReal.ofReal (|X' ω-Y' ω|^p/(p*(p-1))) ∂ν := by
  have cdf_eq {A : Ω → ℝ} {B : Ω' → ℝ} (mA : Measurable A) (mB : Measurable B)
      (law : μ.map A = ν.map B) (x : ℝ) :
      μ.real {ω | A ω ≤ x} = ν.real {ω | B ω ≤ x} := by
    change μ.real (A ⁻¹' Iic x) = ν.real (B ⁻¹' Iic x)
    have h := congrArg (fun m : Measure ℝ => m.real (Iic x)) law
    simpa [map_measureReal_apply mA measurableSet_Iic, map_measureReal_apply mB measurableSet_Iic]
      using h
  have hA := cdf_eq mX mX' lawX
  have hB := cdf_eq mY mY' lawY
  rw [monotoneTransportLayer μ hX hY mX mY hp]
  convert (transportLayerLower ν mX' mY' hp) using 1
  simp only [hinge, hA, hB]

end TranLayer

end

section

/-! Real generalized quantiles driven by the uniform measure on the open unit
interval. Atoms of the target distribution are allowed. -/
namespace TranQuantile

open Filter Set MeasureTheory Measure ProbabilityTheory
open scoped Topology

abbrev OpenUnit := Set.Ioo (0 : ℝ) 1

noncomputable instance openUnitMeasureSpace : MeasureSpace OpenUnit :=
  Measure.Subtype.measureSpace

instance openUnitProbability : IsProbabilityMeasure (volume : Measure OpenUnit) where
  measure_univ := by
    rw [← volume_image_subtype_coe measurableSet_Ioo, Set.image_univ, Subtype.range_coe]
    simp [Real.volume_Ioo]

noncomputable def quantile (μ : Measure ℝ) (u : OpenUnit) : ℝ :=
  sSup {x : ℝ | cdf μ x < (u : ℝ)}

private theorem lower_nonempty (μ : Measure ℝ) (u : OpenUnit) :
    {x : ℝ | cdf μ x < (u : ℝ)}.Nonempty :=
  ((tendsto_cdf_atBot μ).eventually_lt_const u.property.1).exists

private theorem lower_bounded (μ : Measure ℝ) (u : OpenUnit) :
    BddAbove {x : ℝ | cdf μ x < (u : ℝ)} := by
  obtain ⟨y, hy⟩ := ((tendsto_cdf_atTop μ).eventually_const_lt u.property.2).exists
  refine ⟨y, fun x hx => ?_⟩
  by_contra! h
  exact (not_lt_of_ge ((monotone_cdf μ) h.le)) (lt_trans hx hy)

theorem quantile_monotone (μ : Measure ℝ) : Monotone (quantile μ) := by
  intro a b hab
  exact csSup_le_csSup (lower_bounded μ b) (lower_nonempty μ a) (fun _ hx => lt_of_lt_of_le hx (show (a : ℝ) ≤ (b : ℝ) from hab))

theorem quantile_measurable (μ : Measure ℝ) : Measurable (quantile μ) :=
  (quantile_monotone μ).measurable

/-- The preimage of a closed lower ray is the closed uniform ray cut out by
the CDF. Right-continuity of the CDF treats atoms. -/
theorem quantile_le_iff (μ : Measure ℝ) (u : OpenUnit) (x : ℝ) :
    quantile μ u ≤ x ↔ (u : ℝ) ≤ cdf μ x := by
  constructor
  · intro h
    apply le_of_tendsto_of_tendsto (b := 𝓝[>] x) tendsto_const_nhds
      (continuousWithinAt_Ioi_iff_Ici.mpr ((cdf μ).right_continuous x))
    refine eventually_nhdsWithin_of_forall fun y hy => ?_
    by_contra! hbad
    have hs : y ≤ quantile μ u := le_csSup (lower_bounded μ u) hbad
    exact (not_lt_of_ge (hs.trans h)) hy
  · intro h
    apply csSup_le (lower_nonempty μ u)
    intro y hy
    by_contra! hr
    exact (not_lt_of_ge (h.trans ((monotone_cdf μ) hr.le))) hy

theorem uniform_below {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) :
    volume {u : OpenUnit | (u : ℝ) ≤ c} = ENNReal.ofReal c := by
  change volume (((↑) : OpenUnit → ℝ) ⁻¹' Iic c) = ENNReal.ofReal c
  rw [volume_preimage_coe measurableSet_Ioo.nullMeasurableSet measurableSet_Iic]
  rcases hc'.eq_or_lt with rfl | hlt
  · have heq : Iic (1 : ℝ) ∩ Ioo 0 1 = Ioo 0 1 :=
      inter_eq_right.mpr fun _ h => h.2.le
    rw [heq, Real.volume_Ioo, sub_zero]
  · have heq : Iic c ∩ Ioo 0 1 = Ioc 0 c := by
      ext t
      exact ⟨fun ⟨ht, h⟩ => ⟨h.1, ht⟩, fun ⟨hl, hu⟩ => ⟨hu, hl, hu.trans_lt hlt⟩⟩
    rw [heq, Real.volume_Ioc, sub_zero]

/-- The pushforward of uniform measure under the generalized quantile has the
prescribed law, including arbitrary discrete and mixed laws. -/
theorem quantile_law (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (volume : Measure OpenUnit).map (quantile μ) = μ := by
  haveI : IsProbabilityMeasure ((volume : Measure OpenUnit).map (quantile μ)) :=
    isProbabilityMeasure_map (quantile_measurable μ).aemeasurable
  refine Measure.ext_of_Iic _ μ fun x => ?_
  rw [Measure.map_apply (quantile_measurable μ) measurableSet_Iic]
  have heq : quantile μ ⁻¹' Iic x = {u : OpenUnit | (u : ℝ) ≤ cdf μ x} := by
    ext u
    exact quantile_le_iff μ u x
  rw [heq, uniform_below (cdf_nonneg μ x) (cdf_le_one μ x), ofReal_cdf]

end TranQuantile

end

section

/-! Relate the infimum over couplings in the upstream transportPower definition
to the CDF hinge integral normalized in TranLayer. -/

open MeasureTheory Set
open scoped ENNReal

namespace TranLayer

private theorem factorCost {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : Ω → ℝ) {p : ℝ} (hp : 1 < p) :
    (∫⁻ ω, (ENNReal.ofReal |X ω-Y ω|)^p ∂μ) =
      ENNReal.ofReal (p*(p-1)) * ∫⁻ ω, ENNReal.ofReal (|X ω-Y ω|^p/(p*(p-1))) ∂μ := by
  have h : 0 < p*(p-1) := mul_pos (by linarith) (by linarith)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ω => ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by linarith),
    ← ENNReal.ofReal_mul h.le]
  congr 1
  field_simp [show p-1 ≠ 0 by linarith, show p ≠ 0 by linarith]

/-- The one-sided gap between two marginal distribution functions in the CDF
representation of transport cost. This definition depends only on the marginals. -/
noncomputable def marginalHinge (P Q : Measure ℝ) (p : ℝ) (z : ℝ × ℝ) : ℝ≥0∞ :=
  if z.1 ≤ z.2 then ENNReal.ofReal ((z.2-z.1)^(p-2)) *
    ENNReal.ofReal (max (P.real (Iic z.1) - Q.real (Iic z.2)) 0) else 0

private theorem hinge_map {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → ℝ)
    (mX : Measurable X) (mY : Measurable Y) (p : ℝ) (z : ℝ × ℝ) :
    hinge μ X Y p z = marginalHinge (μ.map X) (μ.map Y) p z := by
  unfold hinge marginalHinge
  rw [map_measureReal_apply mX measurableSet_Iic, map_measureReal_apply mY measurableSet_Iic]
  rfl

/-- A joint realization by monotone observables yields the full formula for the
infimum over *all* couplings in the upstream description, with its exact
extended-real power convention. -/
theorem infimumHingeOfMonotone {Ω : Type*} [LinearOrder Ω] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {X Y : Ω → ℝ}
    (hX : Monotone X) (hY : Monotone Y) (mX : Measurable X) (mY : Measurable Y)
    {P Q : Measure ℝ} (lawX : μ.map X = P) (lawY : μ.map Y = Q) {p : ℝ} (hp : 1 < p) :
    (⨅ γ : {γ : Measure (ℝ × ℝ) // γ.fst = P ∧ γ.snd = Q},
      ∫⁻ z, (ENNReal.ofReal |z.1-z.2|)^p ∂(γ : Measure (ℝ × ℝ))) =
    ENNReal.ofReal (p*(p-1)) *
      ∫⁻ z : ℝ × ℝ, marginalHinge P Q p z + marginalHinge Q P p z ∂(volume.prod volume) := by
  have eqnorm : (∫⁻ ω, ENNReal.ofReal (|X ω-Y ω|^p/(p*(p-1))) ∂μ) =
        ∫⁻ z : ℝ × ℝ, marginalHinge P Q p z + marginalHinge Q P p z ∂(volume.prod volume) := by
    rw [monotoneTransportLayer μ hX hY mX mY hp]
    simp only [hinge_map μ X Y mX mY, hinge_map μ Y X mY mX, lawX, lawY]
  rw [← eqnorm, ← factorCost μ X Y hp]
  apply le_antisymm
  · let M := μ.map (fun ω => (X ω,Y ω))
    have marg : M.fst = P ∧ M.snd = Q :=
      ⟨(Measure.fst_map_prodMk mY).trans lawX, (Measure.snd_map_prodMk mX).trans lawY⟩
    refine (iInf_le _ (⟨M,marg⟩ : {γ : Measure (ℝ × ℝ) // γ.fst = P ∧ γ.snd = Q})).trans ?_
    change (∫⁻ z, (ENNReal.ofReal |z.1-z.2|)^p ∂M) ≤ _
    rw [show M = μ.map (fun ω => (X ω,Y ω)) from rfl, lintegral_map (by fun_prop) (mX.prodMk mY)]
  · apply le_iInf
    intro γ
    have : IsFiniteMeasure P := lawX ▸ Measure.isFiniteMeasure_map μ X
    have : IsFiniteMeasure γ.val := ⟨by
      rw [← γ.val.fst_univ, γ.property.1]
      exact measure_lt_top _ _⟩
    have hnorm := monotoneCouplingOptimal μ γ.val hX hY mX mY measurable_fst measurable_snd
      (lawX.trans γ.property.1.symm) (lawY.trans γ.property.2.symm) hp
    rw [factorCost μ X Y hp, factorCost γ.val Prod.fst Prod.snd hp]
    exact mul_le_mul_of_nonneg_left hnorm (by positivity)

end TranLayer

end

section

open MeasureTheory
open scoped ENNReal

namespace OMA.S_arxiv_2610_12740

/-- The infimum defining the submitted transport power is exactly the
two-threshold CDF integral, for any two probability laws on the real line.
The generalized-quantile coupling includes discrete and mixed laws. -/
theorem transportPower_eq_marginalHinges (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {p : ℝ} (hp : 1 < p) :
    transportPower p P Q = ENNReal.ofReal (p * (p - 1)) *
      ∫⁻ z : ℝ × ℝ, TranLayer.marginalHinge P Q p z + TranLayer.marginalHinge Q P p z
        ∂(volume.prod volume) := by
  exact TranLayer.infimumHingeOfMonotone (volume : Measure TranQuantile.OpenUnit)
    (TranQuantile.quantile_monotone P) (TranQuantile.quantile_monotone Q)
    (TranQuantile.quantile_measurable P) (TranQuantile.quantile_measurable Q)
    (TranQuantile.quantile_law P) (TranQuantile.quantile_law Q) hp

end OMA.S_arxiv_2610_12740

end

section

/-!
The even-order signed binomial stencil annihilates every translated polynomial
below its order. Separating the even and odd lattice points therefore gives
positive weights with identical polynomial moments.
-/
namespace TranStencilBinomial

open Finset
open scoped BigOperators fwdDiff Polynomial

private theorem reflected_sign (m r : ℕ) (hr : r ≤ 2*m) :
    (-1 : ℝ) ^ (2*m-r) = (-1 : ℝ) ^ r := by
  rw [neg_one_pow_eq_pow_mod_two (2*m-r), neg_one_pow_eq_pow_mod_two r]
  congr 1
  omega

/-- Any translate of a polynomial of degree below 2m is annihilated by the
order-2m alternating binomial stencil. -/
theorem translated_polynomial (m : ℕ) (P : Polynomial ℝ)
    (hdeg : P.natDegree < 2*m) (z : ℝ) :
    ∑ r ∈ range (2*m+1), (-1 : ℝ)^r * ((2*m).choose r : ℝ) * P.eval (z+r) = 0 := by
  have hf := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hdeg) z
  rw [fwdDiff_iter_eq_sum_shift] at hf
  simp only [Pi.zero_apply, zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast, nsmul_eq_mul, mul_one] at hf
  calc
    _ = ∑ r ∈ range (2*m+1), (-1 : ℝ)^(2*m-r) * ((2*m).choose r : ℝ) *
          P.eval (z+r) := by
      apply sum_congr rfl
      intro r hr
      rw [reflected_sign m r (by have := mem_range.mp hr; omega)]
    _ = 0 := hf

/-- Centered finite difference; z is any real number, in particular −m. -/
theorem translated_moment (m k : ℕ) (hk : k < 2*m) (z : ℝ) :
    ∑ r ∈ range (2*m+1), (-1 : ℝ)^r * ((2*m).choose r : ℝ) * (z+r)^k = 0 := by
  simpa using translated_polynomial m (Polynomial.X ^ k)
    (by simpa only [Polynomial.natDegree_X_pow] using hk) z

/-- Equivalent positive-weight statement on the two parity classes. -/
theorem parity_matched (m k : ℕ) (hk : k < 2*m) (z : ℝ) :
    (∑ r ∈ range (2*m+1), if Even r then ((2*m).choose r : ℝ) * (z+r)^k else 0) =
    (∑ r ∈ range (2*m+1), if Even r then 0 else ((2*m).choose r : ℝ) * (z+r)^k) := by
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  calc
    _ = ∑ r ∈ range (2*m+1), (-1 : ℝ)^r * ((2*m).choose r : ℝ) * (z+r)^k := by
      apply sum_congr rfl
      intro r _
      by_cases h : Even r
      · simp [h, h.neg_one_pow]
      · have ho : Odd r := Nat.not_even_iff_odd.mp h
        simp [h, ho.neg_one_pow]
    _ = 0 := translated_moment m k hk z

end TranStencilBinomial

end

section

/-!
Normalizing a finite signed witness produces two probability laws on the same
atoms. Polynomial moments are preserved and the absolute-value gap can be
bounded using any upper bound for the total variation of the witness.
-/
namespace TranPriorNormalization

open scoped BigOperators

variable {ι : Type*}

def variation (s : Finset ι) (w : ι → ℝ) : ℝ := ∑ i ∈ s, |w i|

noncomputable def positiveWeight (s : Finset ι) (w : ι → ℝ) (i : ι) : ℝ :=
  (|w i| + w i) / variation s w

noncomputable def negativeWeight (s : Finset ι) (w : ι → ℝ) (i : ι) : ℝ :=
  (|w i| - w i) / variation s w

/-- Every test function has exactly the signed expectation gap dictated
by the normalization of the positive and negative Jordan parts. -/
theorem expectation_difference (s : Finset ι) (w f : ι → ℝ) :
    (∑ i ∈ s, positiveWeight s w i * f i) -
      (∑ i ∈ s, negativeWeight s w i * f i) =
      (2 * ∑ i ∈ s, w i * f i) / variation s w := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl (fun i _ => by
    unfold positiveWeight negativeWeight
    ring)

/-- A signed measure of mass zero, with positive absolute-value separation
and vanishing polynomial moments up to order K, produces normalized finite
priors with the same moments and absolute-value separation at least 2η/C. -/
theorem normalized_priors (s : Finset ι) (w u : ι → ℝ) (K : ℕ) (C η : ℝ)
    (hmass : ∑ i ∈ s, w i = 0) (hvar : variation s w ≤ C) (hη : 0 < η)
    (hgap : η ≤ ∑ i ∈ s, w i * |u i|)
    (hmom : ∀ k : ℕ, k ≤ K → ∑ i ∈ s, w i * (u i)^k = 0) :
    (∀ i, 0 ≤ positiveWeight s w i ∧ 0 ≤ negativeWeight s w i) ∧
    (∑ i ∈ s, positiveWeight s w i) = 1 ∧
    (∑ i ∈ s, negativeWeight s w i) = 1 ∧
    (∀ k : ℕ, k ≤ K →
      ∑ i ∈ s, positiveWeight s w i * (u i)^k =
      ∑ i ∈ s, negativeWeight s w i * (u i)^k) ∧
    2 * η / C ≤
      (∑ i ∈ s, positiveWeight s w i * |u i|) -
      (∑ i ∈ s, negativeWeight s w i * |u i|) := by
  have hv : 0 < variation s w := by
    have hv₀ : 0 ≤ variation s w := Finset.sum_nonneg (fun i _ => abs_nonneg (w i))
    by_contra! h
    have hzero : ∑ i ∈ s, |w i| = 0 := le_antisymm h hv₀
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (w i))).mp hzero
    have hz : ∑ i ∈ s, w i * |u i| = 0 := Finset.sum_eq_zero (fun i hi => by
      simp [(abs_eq_zero.mp (hall i hi))])
    linarith
  refine ⟨fun i => ⟨div_nonneg (by linarith [neg_abs_le (w i)]) hv.le,
    div_nonneg (sub_nonneg.mpr (le_abs_self (w i))) hv.le⟩, ?_, ?_, ?_, ?_⟩
  · simp only [positiveWeight, ← Finset.sum_div, Finset.sum_add_distrib, hmass, add_zero]
    exact div_self hv.ne'
  · simp only [negativeWeight, ← Finset.sum_div, Finset.sum_sub_distrib, hmass, sub_zero]
    exact div_self hv.ne'
  · intro k hk
    apply sub_eq_zero.mp
    simpa [hmom k hk] using expectation_difference s w (fun i => (u i)^k)
  · rw [expectation_difference]
    calc
      2 * η / C ≤ 2 * η / variation s w :=
        div_le_div_of_nonneg_left (by linarith) hv hvar
      _ ≤ (2 * ∑ i ∈ s, w i * |u i|) / variation s w :=
        div_le_div_of_nonneg_right (by linarith) hv.le

end TranPriorNormalization

end

section

/-! A finite-difference stencil for moment matching in Tran's critical lower bound.
The centered binomial weights kill low-degree monomials. Dividing by t²−1/16
and adding symmetric correcting atoms at ±1/4 preserves that cancellation. -/

open Finset
open scoped BigOperators fwdDiff

namespace TranCritical.Stencil

noncomputable def node (m k : ℕ) : ℝ := -(m : ℝ) + k

noncomputable def weight (m k : ℕ) : ℝ :=
  ((-1 : ℝ) ^ m / ((2 * m).choose m : ℝ)) *
    ((((-1 : ℤ) ^ (2 * m - k) * (2 * m).choose k : ℤ)) : ℝ)

theorem baseCancel (m j : ℕ) (hj : j < 2 * m) :
    ∑ k ∈ range (2 * m + 1), weight m k * (node m k) ^ j = 0 := by
  have h := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℝ) hj) (-(m : ℝ))
  rw [fwdDiff_iter_eq_sum_shift] at h
  simp only [Pi.zero_apply, nsmul_eq_mul, mul_one, zsmul_eq_mul] at h
  simp only [weight, node, mul_assoc, ← Finset.mul_sum, h, mul_zero]

private theorem offPole (m k : ℕ) : (node m k) ^ 2 - (1 / 4 : ℝ) ^ 2 ≠ 0 := by
  dsimp [node]
  rcases lt_trichotomy k m with h | h | h
  · have hh : (k : ℝ) + 1 ≤ m := by exact_mod_cast (show k+1 ≤ m by omega)
    nlinarith [sq_nonneg ((k : ℝ) - m + 1)]
  · subst k; norm_num
  · have hh : (m : ℝ) + 1 ≤ k := by exact_mod_cast (show m+1 ≤ k by omega)
    nlinarith [sq_nonneg ((k : ℝ) - m - 1)]

noncomputable def symmetric (f : ℝ → ℝ) (z : ℝ) : ℝ := (f z + f (-z)) / 2

/-- Action of the unscaled signed stencil on a test function. -/
noncomputable def action (m : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ k ∈ range (2 * m + 1), weight m k / ((node m k)^2 - (1/4 : ℝ)^2) *
    (symmetric f (node m k) - symmetric f (1/4))

private theorem monomialSym (n : ℕ) (x : ℝ) :
    symmetric (fun t : ℝ => t ^ n) x = ((1 + (-1 : ℝ) ^ n) / 2) * x ^ n := by
  dsimp [symmetric]
  rw [show -x = (-1 : ℝ) * x by ring, mul_pow]
  ring

private theorem monomialStep (n : ℕ) (x : ℝ) :
    symmetric (fun t : ℝ => t ^ (n+2)) x = x^2 * symmetric (fun t : ℝ => t^n) x := by
  simp only [symmetric, pow_add]
  ring

theorem momentCancel (m n : ℕ) (hn : n ≤ 2 * m + 1) :
    action m (fun t : ℝ => t ^ n) = 0 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [action, symmetric]
  | one => simp [action, symmetric]
  | more n ih _ =>
    have hj : n < 2 * m := by omega
    have hprev := ih (by omega)
    have hbase : (∑ k ∈ range (2 * m + 1),
        weight m k * symmetric (fun t : ℝ => t ^ n) (node m k)) = 0 := by
      simp_rw [monomialSym n, mul_left_comm (weight m _) _, ← Finset.mul_sum,
        baseCancel m n hj, mul_zero]
    calc
      _ = ∑ k ∈ range (2 * m + 1), (weight m k *
            symmetric (fun t : ℝ => t ^ n) (node m k) +
          (1/4:ℝ)^2 * (weight m k / ((node m k)^2 - (1/4:ℝ)^2) *
          (symmetric (fun t : ℝ => t^n) (node m k) - symmetric (fun t : ℝ => t^n) (1/4)))) := by
        unfold action
        apply Finset.sum_congr rfl
        intro k _
        rw [monomialStep, monomialStep]
        have ident (v x d u z : ℝ) (hnz : x^2-d^2 ≠ 0) :
            v/(x^2-d^2) * (x^2*u-d^2*z) =
            v*u+d^2*(v/(x^2-d^2)*(u-z)) := by field_simp [hnz]; ring
        exact ident _ _ _ _ _ (offPole m k)
      _ = _ := by
        rw [Finset.sum_add_distrib, hbase, ← Finset.mul_sum]
        change 0 + _ * action m (fun t : ℝ => t^n) = 0
        rw [hprev]; ring

theorem absAction (m : ℕ) :
    action m abs = ∑ k ∈ range (2*m+1), weight m k / (|node m k| + 1/4) := by
  apply Finset.sum_congr rfl
  intro k _
  simp only [symmetric, abs_neg, add_self_div_two]
  rw [abs_of_nonneg (by norm_num : 0 ≤ (1/4:ℝ))]
  have hpos : (0:ℝ) < |node m k| + 1/4 := by positivity
  have ident (v x d : ℝ) (hnz : x^2-d^2 ≠ 0) (hplus : |x|+d ≠ 0) :
      v/(x^2-d^2)*(|x|-d) = v/(|x|+d) := by
    field_simp [hnz,hplus]
    rw [← sq_abs x]
    ring
  exact ident _ _ _ (offPole m k) hpos.ne' 

end TranCritical.Stencil

end

section

open scoped BigOperators

namespace TranStencilBounds

/-- Every finite alternating sum of decreasing nonnegative magnitudes belongs
to the interval between zero and its initial magnitude. -/
theorem alternating_sum_bounds (n : ℕ) (a : ℕ → ℝ)
    (hn : ∀ j, 0 ≤ a j) (ha : ∀ j, a (j+1) ≤ a j) :
    0 ≤ ∑ j ∈ Finset.range n, (-1 : ℝ)^j * a j ∧
    ∑ j ∈ Finset.range n, (-1 : ℝ)^j * a j ≤ a 0 := by
  induction n generalizing a with
  | zero => simpa using hn 0
  | succ n ih =>
    have h := ih (fun j => a (j+1)) (fun j => hn _) (fun j => ha _)
    simp only [Finset.sum_range_succ', pow_succ, mul_neg_one, neg_mul,
      Finset.sum_neg_distrib, pow_zero, one_mul]
    constructor <;> linarith [ha 0, h.1, h.2]

/-- The origin contributes 4. Pairing the two signed atoms at each nonzero
integer yields a gap between 12/5 and 4, uniformly in the number of atoms. -/
theorem quarter_gap (m : ℕ) (a : ℕ → ℝ)
    (hn : ∀ j, 0 ≤ a j) (ha : ∀ j, a (j+1) ≤ a j) (ha0 : a 0 ≤ 1) :
    let g := 4 + 2 * ∑ i ∈ Finset.range m,
      (-1 : ℝ)^(i+1) * (a (i+1) / ((i:ℝ)+1+1/4))
    12/5 ≤ g ∧ g ≤ 4 := by
  dsimp only
  let b : ℕ → ℝ := fun i => a (i+1) / ((i:ℝ)+1+1/4)
  have hpos (i : ℕ) : (0:ℝ) < (i:ℝ)+1+1/4 := by positivity
  have hdec (i : ℕ) : b (i+1) ≤ b i := by
    dsimp only [b]
    push_cast
    exact (div_le_div_of_nonneg_right (ha (i+1)) (by positivity)).trans
      (div_le_div_of_nonneg_left (hn _) (hpos i) (by linarith))
  have hh := alternating_sum_bounds m b (fun j => div_nonneg (hn _) (hpos j).le) hdec
  have hb : b 0 ≤ 4/5 := by
    have h1 := (ha 0).trans ha0
    norm_num [b] at *
    linarith
  have hflip : (∑ i ∈ Finset.range m,
      (-1:ℝ)^(i+1) * (a (i+1) / ((i:ℝ)+1+1/4))) =
      -(∑ i ∈ Finset.range m, (-1:ℝ)^i * b i) := by
    simp [b, pow_succ]
  rw [hflip]
  constructor <;> linarith [hh.1, hh.2]

/-- The quadratic denominator is bounded from below by the adjacent
half-integer product. Its reciprocal telescopes. -/
theorem quarter_reciprocal_sum (m : ℕ) :
    (∑ i ∈ Finset.range m, 1 / (((i:ℝ)+1)^2 - (1/4:ℝ)^2)) ≤ 2 := by
  have step (x : ℝ) (hx : 1 ≤ x) :
      1/(x^2-(1/4:ℝ)^2) ≤ 1/(x-1/2)-1/(x+1/2) := by
    have hl : 0 < x-1/2 := by linarith
    have hr : 0 < x+1/2 := by linarith
    calc
      _ ≤ 1/((x-1/2)*(x+1/2)) :=
        one_div_le_one_div_of_le (mul_pos hl hr) (by nlinarith)
      _ = _ := by
        rw [div_sub_div 1 1 hl.ne' hr.ne']
        congr 1
        ring
  have aux (n : ℕ) :
      (∑ i ∈ Finset.range n, 1 / (((i:ℝ)+1)^2 - (1/4:ℝ)^2)) ≤
        2 - 1 / ((n:ℝ) + 1/2) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hs := step ((n:ℝ)+1) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      rw [show (n:ℝ)+1-1/2 = (n:ℝ)+1/2 by ring] at hs
      push_cast
      linarith
  exact (aux m).trans (sub_le_self _ (by positivity))

/-- Total absolute mass of the symmetric, uncompensated stencil is at most 20:
16 from the origin and at most two from each side. -/
theorem quarter_mass (m : ℕ) (a : ℕ → ℝ) (hn : ∀ j, 0 ≤ a j)
    (hb : ∀ j, a j ≤ 1) :
    16 + 2 * ∑ i ∈ Finset.range m,
      |(-1:ℝ)^(i+1) * a (i+1) / (((i:ℝ)+1)^2 - (1/4:ℝ)^2)| ≤ 20 := by
  have point (i : ℕ) :
      |(-1:ℝ)^(i+1) * a (i+1) / (((i:ℝ)+1)^2 - (1/4:ℝ)^2)| ≤
          1 / (((i:ℝ)+1)^2 - (1/4:ℝ)^2) := by
    have hi : (0:ℝ) ≤ i := by positivity
    have den : 0 ≤ ((i:ℝ)+1)^2 - (1/4:ℝ)^2 := by nlinarith [sq_nonneg (i:ℝ)]
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (hn _), abs_of_nonneg den]
    exact div_le_div_of_nonneg_right (hb _) den
  have h := (Finset.sum_le_sum (s := Finset.range m) (fun i _ => point i)).trans
    (quarter_reciprocal_sum m)
  linarith

end TranStencilBounds

end

section

open Finset
open scoped BigOperators
namespace TranCritical.Stencil

private noncomputable def ratio (m j : ℕ) : ℝ :=
  ((2*m).choose (m+j):ℝ) / ((2*m).choose m : ℝ)

private theorem center_positive (m : ℕ) : 0 < ((2*m).choose m : ℝ) := by
  exact_mod_cast Nat.choose_pos (show m ≤ 2*m by omega)

private theorem ratio_nonneg (m j : ℕ) : 0 ≤ ratio m j := by
  unfold ratio
  positivity

private theorem ratio_zero (m : ℕ) : ratio m 0 = 1 := by
  simp [ratio, (center_positive m).ne']

private theorem ratio_le_one (m j : ℕ) : ratio m j ≤ 1 := by
  unfold ratio
  apply (div_le_one (center_positive m)).mpr
  exact_mod_cast Nat.choose_le_centralBinom (m+j) m

private theorem ratio_dec (m j : ℕ) : ratio m (j+1) ≤ ratio m j := by
  apply div_le_div_of_nonneg_right _ (center_positive m).le
  apply Nat.cast_le.mpr
  by_cases h : j < m
  · have h1 : 2*m - (m+(j+1)) < (2*m)/2 := by omega
    have h2 := Nat.choose_le_succ_of_lt_half_left h1
    rw [Nat.choose_symm (show m+(j+1) ≤ 2*m by omega)] at h2
    rw [show 2*m - (m+(j+1)) + 1 = 2*m - (m+j) by omega,
      Nat.choose_symm (show m+j ≤ 2*m by omega)] at h2
    exact h2
  · rw [Nat.choose_eq_zero_of_lt (by omega : 2*m < m+(j+1))]
    exact Nat.zero_le _

private theorem sign_offset (m j : ℕ) (hj : j ≤ m) :
    (-1:ℝ)^m * (-1:ℝ)^(2*m-(m+j)) = (-1:ℝ)^j := by
  rw [← pow_add, neg_one_pow_eq_pow_mod_two (m+(2*m-(m+j))), neg_one_pow_eq_pow_mod_two j]
  congr 1
  omega

private theorem weight_offset (m j : ℕ) (hj : j ≤ m) :
    weight m (m+j) = (-1:ℝ)^j * ratio m j := by
  unfold weight ratio
  push_cast
  rw [← sign_offset m j hj]
  ring

private theorem weight_reflect (m k : ℕ) (hk : k ≤ 2*m) :
    weight m (2*m-k) = weight m k := by
  unfold weight
  rw [Nat.sub_sub_self hk, Nat.choose_symm hk]
  have he : (-1:ℤ)^k = (-1:ℤ)^(2*m-k) := by
    rw [neg_one_pow_eq_pow_mod_two k, neg_one_pow_eq_pow_mod_two (2*m-k)]
    congr 1
    omega
  rw [he]

private theorem node_reflect (m k : ℕ) (hk : k ≤ 2*m) :
    node m (2*m-k) = -(node m k) := by
  simp only [node, Nat.cast_sub hk, Nat.cast_mul, Nat.cast_ofNat]
  ring

private theorem pair_range (m : ℕ) (f : ℕ → ℝ)
    (h : ∀ k ≤ 2*m, f (2*m-k) = f k) :
    ∑ k ∈ range (2*m+1), f k = f m + 2 * ∑ i ∈ range m, f (m+1+i) := by
  have hl : (∑ i ∈ range m, f i) = ∑ i ∈ range m, f (m+1+i) := by
    rw [← sum_range_reflect f m]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [show m-1-i = 2*m-(m+1+i) by omega, h _ (by omega)]
  rw [show 2*m+1 = (m+1)+m by omega, sum_range_add, sum_range_succ, hl]
  ring

private theorem stencil_pairs (m : ℕ) (F : ℝ → ℝ → ℝ)
    (hF : ∀ w z, F w (-z) = F w z) :
    (∑ k ∈ range (2*m+1), F (weight m k) (node m k)) =
      F 1 0 + 2 * ∑ i ∈ range m,
        F ((-1:ℝ)^(i+1)*ratio m (i+1)) ((i:ℝ)+1) := by
  rw [pair_range m _ (fun k hk => by rw [weight_reflect m k hk, node_reflect m k hk, hF])]
  have hw : weight m m = 1 := by simpa [ratio_zero] using weight_offset m 0 (Nat.zero_le _)
  rw [hw]
  simp only [node, neg_add_cancel]
  congr 2
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [show m+1+i = m+(i+1) by omega, weight_offset m (i+1) (by omega)]
  simp

/-- Uniform separation for the unscaled moment-matching stencil. -/
theorem concrete_abs_gap (m : ℕ) : 12/5 ≤ action m abs := by
  rw [absAction, stencil_pairs m (fun w z => w / (|z| + 1/4)) (fun w z => by simp)]
  have h := (TranStencilBounds.quarter_gap m (ratio m) (ratio_nonneg m) (ratio_dec m)
    (ratio_zero m).le).1
  norm_num only [abs_zero, zero_add, one_div] at *
  have he : (∑ i ∈ range m, (-1:ℝ)^(i+1)*ratio m (i+1) / (|(i:ℝ)+1|+1/4)) =
      ∑ i ∈ range m, (-1:ℝ)^(i+1)*(ratio m (i+1) / ((i:ℝ)+1+1/4)) := by
    apply sum_congr rfl
    intro i _
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ (i:ℝ)+1)]
    ring
  rw [he]
  norm_num at *
  exact h

/-- Uniform total absolute mass before adding the two correcting atoms. -/
theorem concrete_stencil_mass (m : ℕ) :
    ∑ k ∈ range (2*m+1), |weight m k / ((node m k)^2-(1/4:ℝ)^2)| ≤ 20 := by
  rw [stencil_pairs m (fun w z => |w / (z^2-(1/4:ℝ)^2)|) (fun w z => by simp)]
  norm_num
  simpa only [show (1/4:ℝ)^2 = 1/16 by norm_num] using TranStencilBounds.quarter_mass m (ratio m) (ratio_nonneg m) (ratio_le_one m)

end TranCritical.Stencil

namespace TranStencilConcrete
open TranCritical.Stencil
theorem concrete_gap (m : ℕ) : (12/5:ℝ) ≤
    ∑ k ∈ range (2*m+1), weight m k / (|node m k| + 1/4) := by
  simpa only [← absAction] using concrete_abs_gap m

theorem concrete_mass (m : ℕ) :
    ∑ k ∈ range (2*m+1), |weight m k / ((node m k)^2-(1/4:ℝ)^2)| ≤ 20 :=
  concrete_stencil_mass m

end TranStencilConcrete

end

section

/-! Turn the symmetric quarter-point stencil into finite priors on [-1,1]. -/
open Finset
open scoped BigOperators

namespace TranCritical.Stencil

abbrev Atom := ℕ × Bool × Bool

def atomSet (m : ℕ) : Finset Atom := range (2*m+1) ×ˢ (univ : Finset (Bool × Bool))

noncomputable def coeff (m k : ℕ) : ℝ := weight m k / ((node m k)^2-(1/4:ℝ)^2)

noncomputable def rawW (m : ℕ) (s : Atom) : ℝ :=
  if s.2.1 then -(coeff m s.1 / 2) else coeff m s.1 / 2

noncomputable def rawX (m : ℕ) (s : Atom) : ℝ :=
  let r := if s.2.1 then (1/4:ℝ) else node m s.1
  if s.2.2 then -r else r

noncomputable def scaledX (m : ℕ) (s : Atom) : ℝ := rawX m s / m

theorem atomSum (m : ℕ) (f : ℝ → ℝ) :
    ∑ s ∈ atomSet m, rawW m s * f (rawX m s) = action m f := by
  rw [atomSet, Finset.sum_product]
  unfold action
  apply Finset.sum_congr rfl
  intro k _
  simp [Fintype.sum_prod_type, Fintype.sum_bool, rawW, rawX, symmetric, coeff]
  <;> ring

theorem atomTV (m : ℕ) :
    TranPriorNormalization.variation (atomSet m) (rawW m) =
      2 * ∑ k ∈ range (2*m+1), |coeff m k| := by
  rw [TranPriorNormalization.variation, atomSet, Finset.sum_product, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp [Fintype.sum_prod_type, Fintype.sum_bool, rawW, abs_div]
  <;> ring

theorem scaledSupport (m : ℕ) (hm : 0 < m) (s : Atom) (hs : s ∈ atomSet m) :
    |scaledX m s| ≤ 1 := by
  have hk : s.1 < 2*m+1 := Finset.mem_range.mp (Finset.mem_product.mp hs).1
  have hmr : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hkr : (s.1:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast (show s.1 ≤ 2*m by omega)
  have hn : |node m s.1| ≤ (m:ℝ) := by
    rw [abs_le]; unfold node; constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) s.1]
  have hq : |(1/4:ℝ)| ≤ (m:ℝ) := by norm_num; linarith
  unfold scaledX
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m), div_le_one (by positivity : (0:ℝ) < m)]
  rcases s with ⟨k, b, c⟩
  cases b <;> cases c <;> simp only [rawX, Bool.false_eq_true, ↓reduceIte, abs_neg] <;> assumption

theorem scaledMoment (m n : ℕ) (hn : n ≤ 2*m+1) :
    ∑ s ∈ atomSet m, rawW m s * (scaledX m s)^n = 0 := by
  simp only [scaledX, div_pow, ← mul_div_assoc, ← Finset.sum_div]
  rw [atomSum m (fun x : ℝ => x^n), momentCancel m n hn, zero_div]

theorem scaledGap (m : ℕ) :
    ∑ s ∈ atomSet m, rawW m s * |scaledX m s| =
      (∑ k ∈ range (2*m+1), weight m k / (|node m k| + 1/4)) / m := by
  simp only [scaledX, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m), ← mul_div_assoc,
    ← Finset.sum_div]
  rw [atomSum m abs, absAction]

/-- The signed stencil yields two finite probability vectors on [-1,1] with
coincident moments and an explicit absolute-moment gap. -/
theorem priorsFromStencil (m : ℕ) (hm : 0 < m)
    (hgap : (12/5:ℝ) ≤ ∑ k ∈ range (2*m+1), weight m k/(|node m k|+1/4))
    (hmass : (∑ k ∈ range (2*m+1), |coeff m k|) ≤ 20) :
    ∃ pos neg : Atom → ℝ,
      (∀ s, 0 ≤ pos s ∧ 0 ≤ neg s) ∧
      (∀ s ∈ atomSet m, |scaledX m s| ≤ 1) ∧
      (∑ s ∈ atomSet m, pos s) = 1 ∧ (∑ s ∈ atomSet m, neg s) = 1 ∧
      (∀ n ≤ 2*m+1, ∑ s ∈ atomSet m, pos s * (scaledX m s)^n =
        ∑ s ∈ atomSet m, neg s * (scaledX m s)^n) ∧
      3 / (25 * m : ℝ) ≤ (∑ s ∈ atomSet m, pos s * |scaledX m s|) -
        ∑ s ∈ atomSet m, neg s * |scaledX m s| := by
  have hz : (∑ s ∈ atomSet m, rawW m s) = 0 := by
    simpa using scaledMoment m 0 (by omega)
  have hvar : TranPriorNormalization.variation (atomSet m) (rawW m) ≤ 40 := by
    rw [atomTV]; linarith
  have hg : (12 / 5 : ℝ) / m ≤ ∑ s ∈ atomSet m, rawW m s * |scaledX m s| := by
    rw [scaledGap]; exact div_le_div_of_nonneg_right hgap (Nat.cast_nonneg _)
  obtain ⟨hn, h₁, h₂, h₃, h₄⟩ := TranPriorNormalization.normalized_priors
    (atomSet m) (rawW m) (scaledX m) (2*m+1) 40 ((12/5:ℝ)/m) hz hvar (by positivity)
    hg (scaledMoment m)
  refine ⟨_, _, hn, scaledSupport m hm, h₁, h₂, h₃, ?_⟩
  convert h₄ using 1 <;> ring

/-- Two probability vectors supported on [-1,1] match all moments through K;
their first absolute moments differ by at least 3/(25K). -/
theorem matchedPriors (K : ℕ) (hK : 0 < K) :
    ∃ s : Finset Atom, ∃ u pos neg : Atom → ℝ,
      (∀ i, 0 ≤ pos i ∧ 0 ≤ neg i) ∧ (∀ i ∈ s, |u i| ≤ 1) ∧
      (∑ i ∈ s, pos i) = 1 ∧ (∑ i ∈ s, neg i) = 1 ∧
      (∀ n ≤ K, ∑ i ∈ s, pos i * (u i)^n = ∑ i ∈ s, neg i * (u i)^n) ∧
      3 / (25 * K : ℝ) ≤ (∑ i ∈ s, pos i * |u i|) - ∑ i ∈ s, neg i * |u i| := by
  obtain ⟨pos, neg, h₀, hs, h₁, h₂, hm, hgap⟩ := priorsFromStencil K hK
    (TranStencilConcrete.concrete_gap K) (TranStencilConcrete.concrete_mass K)
  exact ⟨_, _, pos, neg, h₀, hs, h₁, h₂, fun n hn => hm n (by omega), hgap⟩

end TranCritical.Stencil

end

/-!
Fixed sample comparison for a single perturbed block of a finite alphabet.
The sample size is deterministic throughout.
-/
namespace CriticalSliced.FixedSample

open Finset
variable {α ι : Type*} [Fintype α]

noncomputable def wordMass (N : ℕ) (q : α → ℝ) (x : Fin N → α) : ℝ :=
  ∏ j, q (x j)

noncomputable def likelihood (N : ℕ) (h : α → ℝ) (u : ℝ) (x : Fin N → α) : ℝ :=
  ∏ j, (1 + u * h (x j))

theorem word_sum (N : ℕ) (f : α → ℝ) :
    ∑ x : Fin N → α, (∏ j, f (x j)) = (∑ a, f a)^N := by
  classical
  simpa using (Finset.sum_pow' (univ : Finset α) f N).symm

theorem likelihood_inner (N : ℕ) (q h : α → ℝ) (b : ℝ) (hq : ∑ a, q a = 1)
    (hh : ∑ a, q a * h a = 0) (hv : ∑ a, q a * h a ^ 2 = b) (u v : ℝ) :
    ∑ x, wordMass N q x * likelihood N h u x * likelihood N h v x =
      (1 + b*u*v)^N := by
  classical
  have one_draw : ∑ a, q a * (1 + u*h a) * (1 + v*h a) = 1 + b*u*v := by
    calc
      _ = ∑ a, (q a + (u+v)*(q a*h a) + (u*v)*(q a*h a^2)) := by
        apply sum_congr rfl
        intro a _
        ring
      _ = _ := by rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hq, hh, hv]; ring
  simp only [wordMass, likelihood, ← prod_mul_distrib]
  rw [word_sum N (fun a => q a * (1 + u*h a) * (1 + v*h a)), one_draw]

private theorem binomial (N : ℕ) (t : ℝ) :
    (1+t)^N = ∑ j ∈ range (N+1), (N.choose j : ℝ) * t^j := by
  simpa only [one_pow, mul_one, mul_comm, add_comm] using (add_pow t 1 N)

theorem square_moment_identity (N : ℕ) (q h : α → ℝ) (b : ℝ) (hq : ∑ a, q a = 1)
    (hh : ∑ a, q a * h a = 0) (hv : ∑ a, q a * h a^2 = b)
    (s : Finset ι) (w u : ι → ℝ) :
    ∑ x, wordMass N q x * (∑ i ∈ s, w i * likelihood N h (u i) x)^2 =
      ∑ j ∈ range (N+1), ((N.choose j : ℝ)*b^j) * (∑ i ∈ s, w i * u i^j)^2 := by
  classical
  let L := likelihood N h
  let Q := wordMass N q
  change (∑ x, Q x * (∑ i ∈ s, w i * L (u i) x)^2) = _
  calc
    _ = ∑ i ∈ s, ∑ l ∈ s, w i * w l * (∑ x, Q x * L (u i) x * L (u l) x) := by
      simp only [pow_two, sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro l _
      apply sum_congr rfl
      intro x _
      ring
    _ = ∑ i ∈ s, ∑ l ∈ s, ∑ j ∈ range (N+1),
          ((N.choose j : ℝ)*b^j) * ((w i*u i^j)*(w l*u l^j)) := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro l _
      rw [show (∑ x, Q x * L (u i) x * L (u l) x) = (1 + b * u i * u l)^N from
        likelihood_inner N q h b hq hh hv _ _, binomial, mul_sum]
      apply sum_congr rfl
      intro j _
      simp only [mul_pow]
      ring
    _ = _ := by
      calc
        _ = ∑ i ∈ s, ∑ j ∈ range (N+1), ∑ l ∈ s,
            ((N.choose j : ℝ)*b^j) * ((w i*u i^j)*(w l*u l^j)) :=
          sum_congr rfl fun _ _ => sum_comm
        _ = _ := by
          rw [sum_comm]
          simp only [pow_two, sum_mul, mul_sum]
          apply sum_congr rfl; intro j _
          apply sum_congr rfl; intro i _
          apply sum_congr rfl; intro l _
          ring

theorem matched_square_bound (N K : ℕ) (q h : α → ℝ) (b z : ℝ)
    (hq : ∑ a, q a = 1) (hh : ∑ a, q a * h a = 0) (hv : ∑ a, q a * h a^2 = b)
    (hb : 0 ≤ b) (hz : 1 ≤ z) (s : Finset ι) (w u : ι → ℝ)
    (matched : ∀ j ≤ K, ∑ i ∈ s, w i*u i^j = 0) (mass : ∑ i ∈ s, |w i| ≤ 2)
    (supp : ∀ i ∈ s, |u i| ≤ 1) :
    z^K * (∑ x, wordMass N q x * (∑ i ∈ s, w i*likelihood N h (u i) x)^2) ≤
      4 * (1+z*b)^N := by
  rw [square_moment_identity N q h b hq hh hv, binomial, mul_sum, mul_sum]
  apply sum_le_sum
  intro j _
  have hmoment : |∑ i ∈ s, w i*u i^j| ≤ 2 := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ mass
    apply sum_le_sum
    intro i hi
    rw [abs_mul, abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (supp i hi))
  have hz0 : 0 ≤ z := by linarith
  by_cases hj : j ≤ K
  · rw [matched j hj]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity
  · have hj' : z^K ≤ z^j := pow_le_pow_right₀ hz (by omega)
    have hm : (∑ i ∈ s, w i*u i^j)^2 ≤ 4 := by
      rw [abs_le] at hmoment
      nlinarith [mul_nonneg (sub_nonneg.mpr hmoment.2) (sub_nonneg.mpr hmoment.1)]
    have h := mul_le_mul hj' hm (sq_nonneg _) (pow_nonneg hz0 j)
    have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (N.choose j : ℝ)*b^j)
    rw [mul_pow]
    calc
      _ = ((N.choose j : ℝ)*b^j) * (z^K * (∑ i ∈ s, w i*u i^j)^2) := by ring
      _ ≤ _ := h'
      _ = _ := by ring

theorem weighted_l1_square_le {β : Type*} [Fintype β] (q t : β → ℝ)
    (hn : ∀ x, 0 ≤ q x) (ht : ∑ x, q x = 1) :
    (∑ x, q x * |t x|)^2 ≤ ∑ x, q x * t x^2 := by
  have hh := sum_mul_sq_le_sq_mul_sq (univ : Finset β)
    (fun x => Real.sqrt (q x)) (fun x => Real.sqrt (q x) * |t x|)
  have hleft x : Real.sqrt (q x) * (Real.sqrt (q x) * |t x|) = q x * |t x| := by
    rw [← mul_assoc, Real.mul_self_sqrt (hn _)]
  simpa only [hleft, mul_pow, Real.sq_sqrt (hn _), sq_abs, ht, one_mul] using hh

/-- The squared L1 discrepancy of two full fixed-size mixture word laws.
After one block is perturbed, its single-draw second moment b is of order K/N. -/
theorem critical_fixed_sample_l1 (N K : ℕ) (q h : α → ℝ) (b : ℝ)
    (hq0 : ∀ a, 0 ≤ q a) (hq : ∑ a, q a = 1) (hh : ∑ a, q a*h a = 0)
    (hv : ∑ a, q a*h a^2 = b) (hb : 0 ≤ b) (hscale : (N:ℝ)*b ≤ (K:ℝ)/64)
    (s : Finset ι) (w u : ι → ℝ) (matched : ∀ j ≤ K, ∑ i ∈ s, w i*u i^j = 0)
    (mass : ∑ i ∈ s, |w i| ≤ 2) (supp : ∀ i ∈ s, |u i| ≤ 1) :
    (∑ x, |∑ i ∈ s, w i * wordMass N (fun a => q a * (1 + u i * h a)) x|)^2 ≤
      4 * (Real.exp (1/8) / 8)^K := by
  classical
  let Q := wordMass N q
  let D := fun x => ∑ i ∈ s, w i * likelihood N h (u i) x
  have hQ x : 0 ≤ Q x := Finset.prod_nonneg (fun j _ => hq0 (x j))
  have hQsum : ∑ x, Q x = 1 := by simp [Q, wordMass, word_sum N q, hq]
  have hfactor x : |∑ i ∈ s, w i * wordMass N (fun a => q a * (1 + u i * h a)) x| =
      Q x * |D x| := by
    rw [← abs_of_nonneg (hQ x), ← abs_mul]
    congr 1
    simp only [Q, D, wordMass, likelihood, Finset.prod_mul_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [hfactor]
  apply (weighted_l1_square_le Q D hQ hQsum).trans
  have h := matched_square_bound N K q _ b 8 hq hh hv hb (by norm_num) s w u matched mass supp
  have hpow : (1+8*b)^N ≤ Real.exp ((K:ℝ)*(1/8)) := by
    calc
      _ ≤ (Real.exp (8*b))^N :=
        pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp (8*b)]) N
      _ = Real.exp ((N:ℝ)*(8*b)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_nat_mul] at hpow
  change (∑ x, Q x * D x ^ 2) ≤ _
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc
    _ = (8:ℝ)^K * (∑ x, Q x * D x^2) := mul_comm _ _
    _ ≤ _ := h
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by norm_num)

end CriticalSliced.FixedSample


/-! A fixed-sample comparison for arbitrarily many separately perturbed
coordinates. The bound applies to mixtures of dependent word counts. -/
namespace CriticalSliced.Hybrid
open Finset
variable {β X : Type*} [Fintype β] [Fintype X]

noncomputable def avg (w : β → ℝ) : (n : ℕ) → ((Fin n → β) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | n+1, f => ∑ a, w a * avg w n (fun u => f (Fin.cons a u))

theorem avg_const (w : β → ℝ) (hw : ∑ a, w a=1) (n : ℕ) (c : ℝ) :
    avg w n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [avg, ih, ← sum_mul, hw, one_mul]

theorem avg_mono {w : β → ℝ} (hw : ∀ a, 0 ≤ w a) (n : ℕ)
    (f g : (Fin n → β) → ℝ) (h : ∀ y, f y ≤ g y) : avg w n f ≤ avg w n g := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    apply sum_le_sum
    intro a _
    exact mul_le_mul_of_nonneg_left (ih _ _ fun y => h (Fin.cons a y)) (hw a)

theorem avg_abs {w : β → ℝ} (hw : ∀ a, 0 ≤ w a) (n : ℕ) (f : (Fin n → β) → ℝ) :
    |avg w n f| ≤ avg w n (fun y => |f y|) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro a _
    rw [abs_mul, abs_of_nonneg (hw a)]
    exact mul_le_mul_of_nonneg_left (ih _) (hw a)

theorem avg_weighted_sum {γ : Type*} [Fintype γ] (w : β → ℝ) (h : γ → ℝ)
    (n : ℕ) (f : γ → (Fin n → β) → ℝ) :
    avg w n (fun y => ∑ j, h j*f j y) = ∑ j, h j * avg w n (f j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [avg]
    conv_lhs =>
      enter [2,b]
      rw [ih (fun j y => f j (Fin.cons b y))]
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro b _
    ring

theorem avg_l1 {w : β → ℝ} (hw : ∀ a, 0 ≤ w a) (hw1 : ∑ a,w a=1)
    (n : ℕ) (H : (Fin n → β) → X → ℝ) (r : ℝ) (h : ∀ y, ∑ x, |H y x| ≤ r) :
    ∑ x, |avg w n (fun y => H y x)| ≤ r := by
  calc
    _ ≤ ∑ x, avg w n (fun y => |H y x|) := sum_le_sum fun x _ => avg_abs hw n _
    _ = avg w n (fun y => ∑ x, |H y x|) := by
      simpa using (avg_weighted_sum w (fun _ : X => (1:ℝ)) n (fun x y => |H y x|)).symm
    _ ≤ avg w n (fun _ => r) := avg_mono hw n _ _ h
    _ = _ := avg_const w hw1 n r

/-- If changing one factor prior changes the conditional sample law by at
most r in L1, the two product-prior mixtures differ by at most n*r. -/
theorem product_prior_l1 [Nonempty β] (p q : β → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hq : ∀ a, 0 ≤ q a) (hp1 : ∑ a, p a = 1) (hq1 : ∑ a, q a = 1)
    (n : ℕ) (F : (Fin n → β) → X → ℝ) (r : ℝ)
    (coord : ∀ (i : Fin n) y, (∑ x, |∑ a, (p a-q a)*F (Function.update y i a) x|) ≤ r) :
    (∑ x, |avg p n (fun u => F u x) - avg q n (fun u => F u x)|) ≤ (n:ℝ)*r := by
  classical
  induction n with
  | zero => simp [avg]
  | succ n ih =>
    let A := fun (x : X) => ∑ a, (p a-q a)*avg p n (fun u => F (Fin.cons a u) x)
    let B := fun (x : X) => ∑ a, q a*(avg p n (fun u => F (Fin.cons a u) x) -
                                          avg q n (fun u => F (Fin.cons a u) x))
    have ha : ∑ x, |A x| ≤ r := by
      have h (y : Fin n → β) := coord 0 (Fin.cons (Classical.choice ‹Nonempty β›) y)
      simp only [Fin.update_cons_zero] at h
      have e := avg_l1 hp hp1 n (fun y x => ∑ a, (p a-q a)*F (Fin.cons a y) x) r h
      simpa only [avg_weighted_sum, A] using e
    have hb : ∑ x, |B x| ≤ (n:ℝ)*r := by
      calc
        _ ≤ ∑ x, ∑ a, q a * |avg p n (fun u => F (Fin.cons a u) x) -
                    avg q n (fun u => F (Fin.cons a u) x)| := by
          apply sum_le_sum
          intro x _
          apply (abs_sum_le_sum_abs _ _).trans
          exact (sum_congr rfl fun a _ => by rw [abs_mul, abs_of_nonneg (hq a)]).le
        _ = ∑ a, q a * (∑ x, |avg p n (fun u => F (Fin.cons a u) x) -
                      avg q n (fun u => F (Fin.cons a u) x)|) := by
          rw [sum_comm]; simp only [mul_sum]
        _ ≤ ∑ a, q a*((n:ℝ)*r) := by
          apply sum_le_sum
          intro a _
          apply mul_le_mul_of_nonneg_left _ (hq a)
          apply ih (fun u x => F (Fin.cons a u) x)
          intro i y
          simpa only [← Fin.cons_update] using coord i.succ (Fin.cons a y)
        _ = _ := by rw [← sum_mul, hq1, one_mul]
    have hd x : avg p (n+1) (fun u => F u x) - avg q (n+1) (fun u => F u x) = A x+B x := by
      simp only [avg, A, B, ← sum_sub_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro a _
      ring
    calc
      _ ≤ ∑ x, (|A x|+|B x|) := sum_le_sum fun x _ => hd x ▸ abs_add_le _ _
      _ = (∑ x, |A x|) + ∑ x, |B x| := sum_add_distrib
      _ ≤ _ := by push_cast; linarith

end CriticalSliced.Hybrid


/-! The critical lower-bound experiment on separated pairs of atoms. These
are the actual fixed-size word probabilities of the mixed observations. -/
namespace CriticalSliced.Blocks
open Finset CriticalSliced.FixedSample CriticalSliced.Hybrid

abbrev Outcome (L : ℕ) := Option (Fin L × Bool)

noncomputable def mass {L : ℕ} (ω δ u : Fin L → ℝ) : Outcome L → ℝ
  | none => 1-∑ j, ω j
  | some (j,b) => ω j/2 + (if b then 1 else -1)*δ j*u j

theorem mass_sum {L : ℕ} (ω δ u : Fin L → ℝ) :
    (∑ x, mass ω δ u x) = 1 := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, mass, if_true, Bool.false_eq_true, if_false, one_mul, neg_one_mul]
  have h j : (ω j/2+δ j*u j)+(ω j/2+-δ j*u j)=ω j := by ring
  simp only [h]
  ring

theorem mass_nonneg {L : ℕ} {ω δ u : Fin L → ℝ}
    (hsum : ∑ j, ω j ≤ 1) (hδ : ∀ j, 0 ≤ δ j) (hs : ∀ j, δ j ≤ ω j/2)
    (hu : ∀ j, |u j| ≤ 1) (x : Outcome L) : 0 ≤ mass ω δ u x := by
  rcases x with _|⟨i,b⟩
  · exact sub_nonneg.mpr hsum
  · have hp := (abs_le.mp (hu i))
    have ha := mul_le_mul_of_nonneg_left hp.1 (hδ i)
    have hb := mul_le_mul_of_nonneg_left hp.2 (hδ i)
    cases b <;> simp [mass] <;> linarith [hs i]

noncomputable def score {L : ℕ} (ω δ : Fin L → ℝ) (i : Fin L) : Outcome L → ℝ
  | none => 0
  | some (j,b) => if j=i then (if b then 1 else -1)*(2*δ i/ω i) else 0

private theorem score_center {L : ℕ} (ω δ u : Fin L → ℝ) (i : Fin L) :
    (∑ x, mass ω δ (Function.update u i 0) x * score ω δ i x) = 0 := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp [Fintype.sum_bool, mass, score, mul_ite, ← ite_add_zero, Function.update_self]
  <;> ring

private theorem score_square {L : ℕ} (ω δ u : Fin L → ℝ) (i : Fin L) (hi : 0 < ω i) :
    (∑ x, mass ω δ (Function.update u i 0) x * (score ω δ i x)^2) = 4*(δ i)^2/ω i := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp [Fintype.sum_bool, mass, score, apply_ite (fun x : ℝ => x^2), mul_ite, ← ite_add_zero]
  field_simp
  <;> ring

theorem perturbed_word_base {L : ℕ} (ω δ u : Fin L → ℝ) (i : Fin L) (hi : 0<ω i) (a : ℝ) :
    mass ω δ (Function.update u i a) =
      fun x => mass ω δ (Function.update u i 0) x * (1+a*score ω δ i x) := by
  funext x
  rcases x with _|⟨j,b⟩
  · simp [mass,score]
  · by_cases e : j=i
    · subst j
      cases b <;> simp [mass,score] <;> field_simp <;> ring
    · simp [mass,score,e,Function.update_of_ne e]

/-- Fixed-sample indistinguishability of the two actual product-prior mixtures.
The baseline masses, perturbation amplitudes, support and matched moments are
the same quantities as in the lower-bound construction. -/
theorem multinomial_mixtures {β : Type*} [Fintype β] [Nonempty β] (N K L : ℕ)
    (p q t : β → ℝ) (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hp1 : ∑ a, p a = 1) (hq1 : ∑ a, q a = 1) (ht : ∀ a, |t a| ≤ 1)
    (hmom : ∀ k ≤ K, ∑ a, p a*t a^k = ∑ a, q a*t a^k)
    (ω δ : Fin L → ℝ) (hω : ∀ i, 0<ω i) (hsum : ∑ j, ω j ≤ 1)
    (hδ : ∀ i, 0≤δ i) (hsmall : ∀ i, δ i≤ω i/2)
    (hscale : ∀ i, (N:ℝ)*(4*(δ i)^2/ω i)≤(K:ℝ)/64) :
    (∑ x : Fin N → Outcome L,
      |avg p L (fun y => wordMass N (mass ω δ (t ∘ y)) x) -
       avg q L (fun y => wordMass N (mass ω δ (t ∘ y)) x)|) ≤
      (L:ℝ) * (2*Real.sqrt ((Real.exp (1/8)/8)^K)) := by
  classical
  apply product_prior_l1 p q hp hq hp1 hq1 L (fun y x => wordMass N (mass ω δ (t ∘ y)) x)
  intro i y
  let u := t ∘ y
  let base := mass ω δ (Function.update u i 0)
  have hb : ∀ x, 0 ≤ base x := by
    apply mass_nonneg hsum hδ hsmall
    intro j
    by_cases e : j=i
    · subst j; simp
    · simpa [Function.update_of_ne e,u] using ht (y j)
  have hW : ∑ a, |p a-q a| ≤ 2 := by
    calc
      _ ≤ ∑ a, (p a+q a) := sum_le_sum fun a _ => by
        simpa [abs_of_nonneg (hp a), abs_of_nonneg (hq a)] using abs_sub (p a) (q a)
      _ = _ := by rw [sum_add_distrib,hp1,hq1]; norm_num
  have ha (a : β) : mass ω δ (t ∘ Function.update y i a) =
       fun x => base x*(1+t a*score ω δ i x) := by
    have he : t ∘ Function.update y i a = Function.update u i (t a) := by
      funext j
      by_cases e : j=i
      · subst j; simp
      · simp [Function.update_of_ne e,u]
    rw [he]
    exact perturbed_word_base ω δ u i (hω i) _
  have h := critical_fixed_sample_l1 N K base (score ω δ i) (4*(δ i)^2/ω i) hb
    (mass_sum _ _ _) (score_center ω δ u i) (score_square ω δ u i (hω i))
    (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (hω i).le) (hscale i) univ (fun a => p a-q a) t
    (fun k hk => by simpa only [sub_mul,sum_sub_distrib,sub_eq_zero] using hmom k hk)
    hW (fun a _ => ht a)
  simp only [ha]
  have he := Real.sq_sqrt (show 0 ≤ (Real.exp (1/8)/8)^K by positivity)
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity) (by nlinarith only [h,he] :
    (∑ x, |∑ a, (p a-q a)*wordMass N (fun x => base x*(1+t a*score ω δ i x)) x|)^2 ≤
    (2*Real.sqrt ((Real.exp (1/8)/8)^K))^2)

end CriticalSliced.Blocks


namespace CriticalSliced.Hybrid
open Finset CriticalSliced.FixedSample
variable {β X : Type*} [Fintype β] [Fintype X]

/-- Product-prior averages are sums with the ordinary product mass. -/
theorem avg_explicit (w : β → ℝ) (n : ℕ) (f : (Fin n → β) → ℝ) :
    avg w n f = ∑ y, wordMass n w y * f y := by
  classical
  induction n with
  | zero =>
    have he (u : Fin 0 → β) : u = Fin.elim0 := Subsingleton.elim _ _
    simp [avg,wordMass,he]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => β)
    rw [← e.sum_comp (fun y => wordMass (n+1) w y*f y),Fintype.sum_prod_type]
    simp only [avg]
    apply sum_congr rfl; intro a _
    rw [ih,mul_sum]
    apply sum_congr rfl; intro y _
    change w a*(wordMass n w y*f (Fin.cons a y)) = wordMass (n+1) w (Fin.cons a y)*f (Fin.cons a y)
    simp only [wordMass]
    rw [Fin.prod_univ_succ (fun j : Fin (n+1) => w ((Fin.cons a y : Fin (n+1) → β) j))]
    simp [mul_assoc]

private theorem linear_avg (w : β → ℝ) (hw1 : ∑ a,w a=1) (n : ℕ)
    (g h : (Fin n → β) → ℝ) (a b c : ℝ) :
    avg w n (fun y => a*g y+b*h y+c) = a*avg w n g+b*avg w n h+c := by
  simp only [avg_explicit, mul_add, sum_add_distrib]
  simp_rw [show ∀ x y z : ℝ, x*(y*z)=y*(x*z) by intros; ring]
  have tot : (∑ y, wordMass n w y)=1 := by simp only [wordMass,word_sum n w,hw1,one_pow]
  simp only [← mul_sum, ← sum_mul, tot,one_mul]

noncomputable def deviation (m : ℝ) (f : β → ℝ) {n : ℕ} (y : Fin n → β) :=
  ∑ j, (f (y j)-m)

theorem product_moments (w f : β → ℝ) (hn : ∀ a, 0 ≤ w a) (hw : ∑ a, w a=1)
    (hf : ∀ a, f a ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    let m := ∑ a, w a*f a
    avg w n (deviation m f)=0 ∧ avg w n (fun y => (deviation m f y)^2) ≤ (n:ℝ) := by
  let m := ∑ a, w a*f a
  have hm0 : 0 ≤ m := sum_nonneg (fun a _ => mul_nonneg (hn a) (hf a).1)
  have hm1 : m ≤ 1 := (sum_le_sum fun a _ => mul_le_of_le_one_right (hn a) (hf a).2).trans hw.le
  have hcent : (∑ a, w a*(f a-m))=0 := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hw,one_mul,m]
    exact sub_self _
  have hsecond : (∑ a, w a*(f a-m)^2) ≤ 1 := by
    apply le_trans _ hw.le
    apply sum_le_sum; intro a _
    apply mul_le_of_le_one_right (hn a)
    have lo : -1 ≤ f a-m := by linarith [(hf a).1]
    have hi : f a-m ≤ 1 := by linarith [(hf a).2]
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo)]
  change avg w n (deviation m f)=0 ∧ avg w n (fun y => (deviation m f y)^2) ≤ (n:ℝ)
  induction n with
  | zero => simp [avg,deviation]
  | succ n ih =>
    have he (a : β) (y : Fin n → β) : deviation m f (Fin.cons a y) = (f a-m)+deviation m f y := by
      simp [deviation,Fin.sum_univ_succ]; ring
    have mean (a : β) : avg w n (fun y => f a-m+deviation m f y) = f a-m := by
      simpa [ih.1,add_comm] using linear_avg w hw n (deviation m f) (deviation m f) 1 0 (f a-m)
    have sq (a : β) : avg w n (fun y => (f a-m+deviation m f y)^2) =
        avg w n (fun y => (deviation m f y)^2)+(f a-m)^2 := by
      convert linear_avg w hw n (fun y => (deviation m f y)^2) (deviation m f) 1 (2*(f a-m)) ((f a-m)^2) using 1
      · congr 1; funext y; ring
      · rw [ih.1]; ring
    constructor
    · simp only [avg,he,mean,hcent]
    · simp only [avg,he,sq,mul_add,sum_add_distrib,← sum_mul,hw,one_mul]
      push_cast; linarith [ih.2]

theorem product_mean_deviation (w f : β → ℝ) (hn : ∀ a, 0 ≤ w a) (hw : ∑ a, w a=1)
    (hf : ∀ a, f a ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    avg w n (fun y => |deviation (∑ a, w a*f a) f y|) ≤ Real.sqrt (n:ℝ) := by
  let g := @deviation β (∑ a, w a*f a) f n
  have hsq := (product_moments w f hn hw hf n).2
  rw [avg_explicit] at hsq
  have ht : (∑ y,wordMass n w y) = 1 := by simp only [wordMass,word_sum n w,hw,one_pow]
  have hh := weighted_l1_square_le (wordMass n w) g (fun y => prod_nonneg fun i _ => hn (y i)) ht
  rw [avg_explicit]
  apply Real.le_sqrt_of_sq_le
  exact hh.trans hsq

/-- A testing bound for arbitrary statistics and random prior targets. The L1
term is computed on the actual two marginal data laws, even when the observations
are dependent after integrating out their parameter. -/
theorem bayes_absolute (w₀ w₁ : β → ℝ) (h₀ : ∀ b, 0 ≤ w₀ b) (h₁ : ∀ b, 0 ≤ w₁ b)
    (h0 : ∑ b,w₀ b=1) (h1 : ∑ b,w₁ b=1) (L : ℕ)
    (law : (Fin L → β) → X → ℝ) (hn : ∀ y x, 0 ≤ law y x) (hM : ∀ y, ∑ x,law y x=1)
    (target : (Fin L → β) → ℝ) (T : X → ℝ) (m₀ m₁ : ℝ) (hm : m₀ ≤ m₁) :
    let D i x := avg i L (fun u => law u x)
    let loss i := avg i L (fun y => ∑ x, law y x * |T x-target y|)
    let spread i m := avg i L (fun y => |target y-m|)
    (m₁-m₀)*(1-∑ x, |D w₀ x-D w₁ x|) ≤ loss w₀+loss w₁+spread w₀ m₀+spread w₁ m₁ := by
  classical
  let D := fun w (x : X) => avg w L (fun u => law u x)
  have pos w (hw : ∀ b, 0 ≤ w b) x : 0 ≤ D w x := by
    rw [show D w x = _ from avg_explicit _ _ _]
    exact sum_nonneg fun y _ => mul_nonneg (prod_nonneg fun j _ => hw (y j)) (hn _ _)
  have total w (hw : ∑ b, w b=1) : ∑ x, D w x = 1 := by
    have he := avg_weighted_sum w (fun _ : X => (1:ℝ)) L (fun x y => law y x)
    simpa only [one_mul,hM,avg_const w hw] using he.symm
  have hmin : 1-∑ x, |D w₀ x-D w₁ x| ≤ ∑ x, min (D w₀ x) (D w₁ x) := by
    rw [← total w₀ h0,← sum_sub_distrib]
    apply sum_le_sum; intro x _
    exact le_min (by linarith [abs_nonneg (D w₀ x-D w₁ x)]) (by linarith [le_abs_self (D w₀ x-D w₁ x)])
  have point x : (m₁-m₀)*min (D w₀ x) (D w₁ x) ≤ D w₀ x*|T x-m₀|+D w₁ x*|T x-m₁| := by
    have htri : m₁-m₀ ≤ |T x-m₀|+|T x-m₁| := by
      have e := abs_sub_le m₁ (T x) m₀
      rw [abs_of_nonneg (sub_nonneg.mpr hm),abs_sub_comm m₁ (T x),add_comm] at e
      exact e
    calc
      _ ≤ (|T x-m₀|+|T x-m₁|)*min (D w₀ x) (D w₁ x) :=
        mul_le_mul_of_nonneg_right htri (le_min (pos _ h₀ _) (pos _ h₁ _))
      _ ≤ _ := by
        rw [add_mul]
        exact add_le_add (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))
          (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _))
  have comp w (hw : ∀ b, 0 ≤ w b) (hw1 : ∑ b,w b=1) m :
      (∑ x, D w x*|T x-m|) ≤ avg w L (fun y => ∑ x,law y x*|T x-target y|)
        +avg w L (fun y => |target y-m|) := by
    have he := avg_weighted_sum w (fun x => |T x-m|) L (fun x y => law y x)
    rw [show (∑ x, D w x*|T x-m|)=avg w L (fun y => ∑ x, |T x-m| *law y x) by
      simpa only [D,mul_comm] using he.symm]
    have hc := linear_avg w hw1 L (fun y => ∑ x, law y x*|T x-target y|) (fun y => |target y-m|) 1 1 0
    simp only [one_mul,add_zero] at hc
    rw [← hc]
    apply avg_mono hw
    intro y
    calc
      _ ≤ ∑ x, law y x * (|T x-target y|+|target y-m|) := by
        apply sum_le_sum; intro x _
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (hn _ _)
      _ = _ := by simp only [mul_add,sum_add_distrib,← sum_mul,hM,one_mul]
  have h : (m₁-m₀)*(1-∑ x, |D w₀ x-D w₁ x|) ≤ ∑ x, (D w₀ x*|T x-m₀|+D w₁ x*|T x-m₁|) :=
    (mul_le_mul_of_nonneg_left hmin (sub_nonneg.mpr hm)).trans (by
      rw [mul_sum]
      exact sum_le_sum fun x _ => point x)
  rw [sum_add_distrib] at h
  dsimp only
  linarith only [h,comp _ h₀ h0 m₀,comp _ h₁ h1 m₁]

end CriticalSliced.Hybrid


/-! Minimax separation for the full finite multinomial block experiment. -/
namespace CriticalSliced.Blocks
open Finset CriticalSliced.Hybrid CriticalSliced.FixedSample

theorem difficult_law {β : Type*} [Fintype β] [Nonempty β] (N K L : ℕ)
    (p q t : β → ℝ) (hp : ∀ a,0 ≤ p a) (hq : ∀ a,0 ≤ q a)
    (hp1 : ∑ a,p a=1) (hq1 : ∑ a,q a=1) (ht : ∀ a, |t a| ≤ 1)
    (hmom : ∀ k ≤ K, (∑ a, p a*t a^k) = ∑ a, q a*t a^k)
    (ω δ : Fin L → ℝ) (hω : ∀ i,0<ω i) (hsum : ∑ i,ω i ≤ 1)
    (hδ : ∀ i,0 ≤ δ i) (hsmall : ∀ i,δ i ≤ ω i/2)
    (hscale : ∀ i,(N:ℝ)*(4*(δ i)^2/ω i) ≤ (K:ℝ)/64)
    (A g : ℝ) (hA : 0 ≤ A) (hg : 0 ≤ g)
    (hgap : g ≤ (∑ a,q a*|t a|) - ∑ a,p a*|t a|)
    (hclose : (L:ℝ)*(2*Real.sqrt ((Real.exp (1/8)/8)^K)) ≤ 1/4)
    (hconc : 2*Real.sqrt (L:ℝ) ≤ (L:ℝ)*g/4)
    (T : (Fin N → Outcome L) → ℝ) :
    ∃ u : Fin L → ℝ, (∀ i, |u i| ≤ 1) ∧ A*(L:ℝ)*g/4 ≤ 
      ∑ x, wordMass N (mass ω δ u) x * |T x - A * (∑ i, |u i|)| := by
  classical
  let f := fun a => |t a|
  let target := fun y : Fin L → β => A * ∑ i, f (y i)
  let D := fun (y : Fin L → β) => wordMass N (mass ω δ (t ∘ y))
  let m := fun (w : β → ℝ) => (∑ a, w a*f a)
  let M := fun (w : β → ℝ) => A*(L:ℝ)*m w
  let loss := fun y => ∑ x, D y x * |T x-target y|
  have dn y x : 0 ≤ D y x := prod_nonneg fun j _ => mass_nonneg hsum hδ hsmall (fun i => ht (y i)) _
  have dt y : ∑ x, D y x=1 := by simp only [D,wordMass,word_sum N (mass ω δ (t ∘ y)),mass_sum,one_pow]
  have delta : A*(L:ℝ)*g ≤ M q-M p := by
    calc
      _ ≤ (A*(L:ℝ))*(m q-m p) := mul_le_mul_of_nonneg_left hgap (by positivity)
      _ = _ := by dsimp [M]; ring
  have dg : M p ≤ M q := by linarith [show 0 ≤ A*(L:ℝ)*g by positivity]
  have rc := bayes_absolute p q hp hq hp1 hq1 L D dn dt target T (M p) (M q) dg
  have sd (w : β → ℝ) (hn : ∀ a,0 ≤ w a) (hw : ∑ a,w a=1) :
      avg w L (fun y => |target y-M w|) ≤ A*Real.sqrt (L:ℝ) := by
    have e y : target y-M w=A*deviation (m w) f y := by
      dsimp [target,M,deviation]
      rw [sum_sub_distrib]
      simp; ring
    simp only [e,abs_mul,abs_of_nonneg hA]
    rw [avg_explicit]
    calc
      _ = A * avg w L (fun y => |deviation (m w) f y|) := by
        rw [avg_explicit,mul_sum]
        apply sum_congr rfl; intro y _; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (product_mean_deviation w f hn hw (fun a => ⟨abs_nonneg _,ht a⟩) L) hA
  have cd := (multinomial_mixtures N K L p q t hp hq hp1 hq1 ht hmom ω δ hω hsum hδ hsmall hscale).trans hclose
  let TV := ∑ x, |avg p L (fun u => D u x)-avg q L (fun u => D u x)|
  change TV ≤ 1/4 at cd
  have hprod : (A*(L:ℝ)*g)*(3/4) ≤ (M q-M p)*(1-TV) :=
    mul_le_mul delta (by linarith) (by norm_num) (sub_nonneg.mpr dg)
  change (M q-M p)*(1-TV) ≤ avg p L loss+avg q L loss+
    avg p L (fun y => |target y-M p|)+avg q L (fun y => |target y-M q|) at rc
  obtain ⟨y,_,hy⟩ := (univ : Finset (Fin L → β)).exists_max_image loss univ_nonempty
  have bound w (hw : ∀ a,0 ≤ w a) (hw1 : ∑ a,w a=1) : avg w L loss ≤ loss y := by
    exact (avg_mono hw L loss (fun _ => loss y) (fun v => hy v (mem_univ v))).trans_eq (avg_const w hw1 L _)
  refine ⟨t ∘ y, fun i => ht _, ?_⟩
  change A*(L:ℝ)*g/4 ≤ loss y
  have spread := mul_le_mul_of_nonneg_left hconc hA
  have sp : 2*(A*Real.sqrt (L:ℝ)) ≤ A*(L:ℝ)*g/4 := calc
    _ = A*(2*Real.sqrt (L:ℝ)) := by ring
    _ ≤ _ := spread
    _ = _ := by ring
  linarith only [hprod, rc, sd p hp hp1, sd q hq hq1, bound p hp hp1, bound q hq hq1, sp]

end CriticalSliced.Blocks


/-! Apply the constructed moment-matching priors to the full finite experiment. -/
namespace CriticalSliced.Blocks
open Finset CriticalSliced.FixedSample

theorem finite_minimax_lower (N K L : ℕ) (hK : 0 < K)
    (ω δ : Fin L → ℝ) (hω : ∀ i, 0 < ω i) (hsum : ∑ i, ω i ≤ 1)
    (hδ : ∀ i, 0 ≤ δ i) (hsmall : ∀ i, δ i ≤ ω i / 2)
    (hscale : ∀ i, (N : ℝ) * (4 * (δ i)^2 / ω i) ≤ (K : ℝ) / 64)
    (A : ℝ) (hA : 0 ≤ A)
    (hclose : (L : ℝ) * (2 * Real.sqrt ((Real.exp (1/8)/8)^K)) ≤ 1/4)
    (hconc : 2 * Real.sqrt (L : ℝ) ≤ (L : ℝ) * (3 / (25 * K : ℝ)) / 4)
    (T : (Fin N → Outcome L) → ℝ) :
    ∃ u : Fin L → ℝ, (∀ i, |u i| ≤ 1) ∧
      3 * A * L / (100 * K) ≤
        ∑ x, wordMass N (mass ω δ u) x * |T x - A * (∑ i, |u i|)| := by
  classical
  obtain ⟨s,t,p,q,hn,ht,hp,hq,hm,hgap⟩ := TranCritical.Stencil.matchedPriors K hK
  have hs : s.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he] at hp
    simp at hp
  let : Nonempty ↥s := hs.to_subtype
  have cv (f : TranCritical.Stencil.Atom → ℝ) :
      (∑ j : ↥s, f (↑j)) = ∑ j ∈ s, f j := by
    rw [Finset.univ_eq_attach, Finset.sum_attach]
  obtain ⟨u,hu,hw⟩ := difficult_law (β := ↥s) N K L
    (fun j => q j) (fun j => p j) (fun j => t j)
    (fun j => (hn j).2) (fun j => (hn j).1)
    ((cv q).trans hq) ((cv p).trans hp) (fun j => ht j j.2)
    (fun k hk => by simpa only [cv (fun j => q j * (t j)^k),cv (fun j => p j * (t j)^k)]
                    using (show (∑ j ∈ s, q j*(t j)^k) = _ from (hm k hk).symm))
    ω δ hω hsum hδ hsmall hscale A (3/(25*K)) hA (by positivity)
    (by simpa only [cv (fun j => p j*|t j|),cv (fun j => q j*|t j|)] using hgap)
    hclose hconc T
  refine ⟨u,hu,le_trans ?_ hw⟩
  exact le_of_eq (by ring)
end CriticalSliced.Blocks


/-! The fixed comparison law can supply an independent sample of any size.
Averaging over that sample transfers the bound to arbitrary two-sample estimators. -/
namespace CriticalSliced.Blocks
open Finset CriticalSliced.FixedSample

theorem two_sample_minimax_lower {γ : Type*} [Fintype γ] (N K L : ℕ) (hK : 0 < K)
    (ω δ : Fin L → ℝ) (hω : ∀ i, 0 < ω i) (hsum : ∑ i, ω i ≤ 1)
    (hδ : ∀ i, 0 ≤ δ i) (hsmall : ∀ i, δ i ≤ ω i / 2)
    (hscale : ∀ i, (N : ℝ) * (4 * (δ i)^2 / ω i) ≤ (K : ℝ) / 64)
    (A : ℝ) (hA : 0 ≤ A)
    (hclose : (L : ℝ) * (2 * Real.sqrt ((Real.exp (1/8)/8)^K)) ≤ 1/4)
    (hconc : 2 * Real.sqrt (L : ℝ) ≤ (L : ℝ) * (3 / (25 * K : ℝ)) / 4)
    (Q : γ → ℝ) (hQ : ∀ y, 0 ≤ Q y) (hQ1 : ∑ y, Q y = 1)
    (T : (Fin N → Outcome L) → γ → ℝ) :
    ∃ u : Fin L → ℝ, (∀ i, |u i| ≤ 1) ∧
      3 * A * L / (100 * K) ≤ ∑ x, ∑ y,
        wordMass N (mass ω δ u) x * Q y * |T x y - A * (∑ i, |u i|)| := by
  classical
  obtain ⟨u,hu,hr⟩ := finite_minimax_lower N K L hK ω δ hω hsum hδ hsmall hscale A hA
    hclose hconc (fun x => ∑ y, Q y*T x y)
  let C := A*(∑ i, |u i|)
  refine ⟨u,hu,hr.trans (sum_le_sum fun x _ => ?_)⟩
  have hx : 0 ≤ wordMass N (mass ω δ u) x :=
    prod_nonneg fun j _ => mass_nonneg hsum hδ hsmall hu _
  have eq : (∑ y, Q y*T x y)-C = ∑ y, Q y*(T x y-C) := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hQ1,one_mul]
  change wordMass N (mass ω δ u) x * |(∑ y, Q y*T x y)-C| ≤ _
  rw [eq]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hx
    _ = _ := by
      simp only [abs_mul,abs_of_nonneg (hQ _),mul_sum,mul_assoc,C]
end CriticalSliced.Blocks


/-! The endpoint p=1: equality of the cost in the statement and the integral of
the absolute difference of the CDFs, including atoms and infinite first moments. -/
namespace TranLayer
open MeasureTheory Set
open scoped ENNReal

private noncomputable def linePart (a b t : ℝ) : ℝ≥0∞ := if a ≤ t ∧ t < b then 1 else 0

private theorem linePart_meas {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) :
    Measurable (fun z : Ω × ℝ => linePart (X z.1) (Y z.1) z.2) :=
  Measurable.ite ((measurableSet_le (hX.comp measurable_fst) measurable_snd).inter
    (measurableSet_lt measurable_snd (hY.comp measurable_fst))) measurable_const measurable_const

private theorem linePart_int (a b : ℝ) :
    (∫⁻ t, linePart a b t) = ENNReal.ofReal (b-a) := by
  have e : linePart a b = (Ico a b).indicator (fun _ => 1) := by
    funext t; simp only [linePart,indicator,mem_Ico]
  rw [e,lintegral_indicator_const measurableSet_Ico,one_mul,Real.volume_Ico]

private theorem abs_parts (a b : ℝ) :
    ENNReal.ofReal |a-b| = ENNReal.ofReal (a-b)+ENNReal.ofReal (b-a) := by
  rcases le_total a b with h | h
  · rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr h),zero_add,abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
  · rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr h),add_zero,abs_of_nonneg (sub_nonneg.mpr h)]

theorem absolute_cost_crossings {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {X Y : Ω → ℝ} (mX : Measurable X) (mY : Measurable Y) :
    (∫⁻ ω, ENNReal.ofReal |X ω-Y ω| ∂μ) =
      ∫⁻ t : ℝ, μ {ω | X ω ≤ t ∧ t < Y ω} + μ {ω | Y ω ≤ t ∧ t < X ω} := by
  let f := fun (ω : Ω) (t : ℝ) => linePart (X ω) (Y ω) t + linePart (Y ω) (X ω) t
  have hm : Measurable (Function.uncurry f) := (linePart_meas mX mY).add (linePart_meas mY mX)
  have line (ω : Ω) : ENNReal.ofReal |X ω-Y ω| = ∫⁻ t, f ω t := by
    have h : Measurable (linePart (X ω) (Y ω)) := Measurable.ite
      ((measurableSet_le measurable_const measurable_id).inter (measurableSet_lt measurable_id measurable_const))
      measurable_const measurable_const
    rw [abs_parts,add_comm]
    simp only [f,lintegral_add_left h,linePart_int]
  simp_rw [line]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun t => ?_
  have cut {A B : Ω → ℝ} (mA : Measurable A) (mB : Measurable B) :
      MeasurableSet {ω | A ω ≤ t ∧ t < B ω} :=
    (measurableSet_le mA measurable_const).inter (measurableSet_lt measurable_const mB)
  have ind (A B : Ω → ℝ) (ω : Ω) : linePart (A ω) (B ω) t =
      ({v | A v ≤ t ∧ t < B v} : Set Ω).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    simp only [linePart,indicator,mem_ofPred_eq]
  simp only [f,ind,lintegral_add_left (measurable_const.indicator (cut mX mY)),
    lintegral_indicator_const (cut mX mY),lintegral_indicator_const (cut mY mX),one_mul]

private theorem cdf_gap_lt_crossings {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (X Y : Ω → ℝ) (t : ℝ) :
    ENNReal.ofReal |μ.real {ω | X ω ≤ t}-μ.real {ω | Y ω ≤ t}| ≤
      μ {ω | X ω ≤ t ∧ t < Y ω}+μ {ω | Y ω ≤ t ∧ t < X ω} := by
  have dir (A B : Ω → ℝ) : ENNReal.ofReal (μ.real {ω | A ω ≤ t}-μ.real {ω | B ω ≤ t}) ≤
      μ {ω | A ω ≤ t ∧ t < B ω} := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (crossingLower μ A B t t))
  rw [abs_parts]
  exact add_le_add (dir X Y) (dir Y X)

private theorem cdf_gap_eq_crossings {Ω : Type*} [LinearOrder Ω] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {X Y : Ω → ℝ}
    (hX : Monotone X) (hY : Monotone Y) (mX : Measurable X) (mY : Measurable Y) (t : ℝ) :
    ENNReal.ofReal |μ.real {ω | X ω ≤ t}-μ.real {ω | Y ω ≤ t}| =
      μ {ω | X ω ≤ t ∧ t < Y ω}+μ {ω | Y ω ≤ t ∧ t < X ω} := by
  have dir {A B : Ω → ℝ} (hA : Monotone A) (hB : Monotone B) (mB : Measurable B) :
      ENNReal.ofReal (μ.real {ω | A ω ≤ t}-μ.real {ω | B ω ≤ t}) = μ {ω | A ω ≤ t ∧ t < B ω} := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    change _ = ENNReal.ofReal (μ.real _)
    rw [crossingHinge μ hA hB mB]
    simp [ENNReal.ofReal_max]
  rw [abs_parts,dir hX hY mY,dir hY hX mX]

private theorem cdfLaw {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) {A : Ω → ℝ}
      (mA : Measurable A) (t : ℝ) : (ν.map A).real (Iic t) = ν.real {ω | A ω ≤ t} :=
    map_measureReal_apply mA measurableSet_Iic

theorem transportPower_one_eq_cdf (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    OMA.S_arxiv_2610_12740.transportPower 1 P Q =
      ∫⁻ t : ℝ, ENNReal.ofReal |P.real (Iic t)-Q.real (Iic t)| := by
  let μ : Measure TranQuantile.OpenUnit := volume
  let X := TranQuantile.quantile P
  let Y := TranQuantile.quantile Q
  have mX := TranQuantile.quantile_measurable P
  have mY := TranQuantile.quantile_measurable Q
  unfold OMA.S_arxiv_2610_12740.transportPower
  simp only [ENNReal.rpow_one]
  apply le_antisymm
  · let M := μ.map (fun ω => (X ω,Y ω))
    have marg : M.fst = P ∧ M.snd = Q :=
      ⟨(Measure.fst_map_prodMk mY).trans (TranQuantile.quantile_law P),
       (Measure.snd_map_prodMk mX).trans (TranQuantile.quantile_law Q)⟩
    refine (iInf_le _ (⟨M,marg⟩ : {γ : Measure (ℝ × ℝ) // γ.fst = P ∧ γ.snd = Q})).trans ?_
    change (∫⁻ z : ℝ × ℝ, ENNReal.ofReal |z.1-z.2| ∂μ.map (fun ω => (X ω,Y ω))) ≤ _
    rw [lintegral_map (by fun_prop) (mX.prodMk mY),absolute_cost_crossings μ mX mY]
    apply lintegral_mono
    intro t
    dsimp only
    rw [← cdf_gap_eq_crossings μ (TranQuantile.quantile_monotone P) (TranQuantile.quantile_monotone Q) mX mY t]
    rw [← cdfLaw μ mX t,← cdfLaw μ mY t]
    exact le_of_eq (by rw [show μ.map X=P from TranQuantile.quantile_law P, show μ.map Y=Q from TranQuantile.quantile_law Q])
  · apply le_iInf
    intro γ
    have : IsFiniteMeasure γ.val := ⟨by
      rw [← γ.val.fst_univ,γ.property.1]; exact measure_lt_top _ _⟩
    rw [absolute_cost_crossings γ.val measurable_fst measurable_snd]
    apply lintegral_mono
    intro t
    have P' : γ.val.map Prod.fst=P := γ.property.1
    have Q' : γ.val.map Prod.snd=Q := γ.property.2
    have e₁ := (congrArg (fun ν : Measure ℝ => ν.real (Iic t)) P').symm.trans (cdfLaw γ.val measurable_fst t)
    have e₂ := (congrArg (fun ν : Measure ℝ => ν.real (Iic t)) Q').symm.trans (cdfLaw γ.val measurable_snd t)
    dsimp only at e₁ e₂ ⊢
    rw [e₁,e₂]
    exact cdf_gap_lt_crossings γ.val Prod.fst Prod.snd t

end TranLayer


/-! A geometric choice of the number of blocks gives logarithmic matching
degree and satisfies both fixed-sample comparison inequalities explicitly. -/
namespace CriticalSliced.Blocks
open Finset CriticalSliced.FixedSample

private theorem dyadic_growth (l : ℕ) (hl : 16 ≤ l) : 1600*l ≤ 3*2^l := by
  induction l,hl using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    calc
      1600*(j+1) ≤ 2*(1600*j) := by omega
      _ ≤ 2*(3*2^j) := Nat.mul_le_mul_left 2 ih
      _ = _ := by rw [pow_succ]; ring

theorem calibration (l : ℕ) (hl : 16 ≤ l) :
    (4^l : ℝ) * (2*Real.sqrt ((Real.exp (1/8)/8)^(8*l))) ≤ 1/4 ∧
    2*Real.sqrt (4^l : ℝ) ≤ 4^l*(3/(25*(8*l):ℝ))/4 := by
  let x := (2:ℝ)^l
  have hx : 0 < x := by dsimp [x]; positivity
  have four : (4:ℝ)^l=x^2 := by
    dsimp [x]; rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have growth' : 1600*(l:ℝ) ≤ 3*x := by
    dsimp [x]; exact_mod_cast dyadic_growth l hl
  have hl' : (16:ℝ) ≤ (l:ℝ) := by exact_mod_cast hl
  have large : 4 ≤ x := by linarith
  have ex : Real.exp (1/8)/8 ≤ 1/2 := by
    linarith [(Real.exp_le_exp.mpr (show (1:ℝ)/8 ≤ 1 by norm_num)).trans_lt Real.exp_one_lt_three]
  have p : (Real.exp (1/8)/8)^(8*l) ≤ (1/x^4)^2 := by
    calc
      _ ≤ (1/2:ℝ)^(8*l) := pow_le_pow_left₀ (by positivity) ex _
      _ = _ := by dsimp [x]; rw [one_div,inv_pow,one_div,inv_pow,← pow_mul,← pow_mul]; congr 2; omega
  have root : Real.sqrt ((Real.exp (1/8)/8)^(8*l)) ≤ 1/x^4 :=
    (Real.sqrt_le_sqrt p).trans_eq (Real.sqrt_sq (by positivity))
  rw [four,Real.sqrt_sq hx.le]
  constructor
  · calc
      _ ≤ x^2*(2*(1/x^4)) := by gcongr
      _ = 2/x^2 := by field_simp
      _ ≤ 1/4 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hx) (by norm_num)]
        nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 4) large]
  · have lp : 0 < (l:ℝ) := by linarith
    field_simp
    nlinarith only [growth']

theorem calibrated_two_sample_lower {γ : Type*} [Fintype γ] (N l : ℕ) (hl : 16 ≤ l)
    (ω δ : Fin (4^l) → ℝ) (hω : ∀ i, 0 < ω i) (hsum : ∑ i, ω i ≤ 1)
    (hδ : ∀ i, 0 ≤ δ i) (hsmall : ∀ i, δ i ≤ ω i/2)
    (hscale : ∀ i, (N:ℝ)*(4*(δ i)^2/ω i) ≤ (8*l:ℝ)/64)
    (A : ℝ) (hA : 0 ≤ A) (Q : γ → ℝ) (hQ : ∀ y, 0 ≤ Q y) (hQ1 : ∑ y, Q y=1)
    (T : (Fin N → Outcome (4^l)) → γ → ℝ) :
    ∃ u : Fin (4^l) → ℝ, (∀ i, |u i| ≤ 1) ∧
      3*A*(4^l)/(100*(8*l):ℝ) ≤ ∑ x, ∑ y,
        wordMass N (mass ω δ u) x * Q y * |T x y - A*(∑ i, |u i|)| := by
  obtain ⟨h₁,h₂⟩ := calibration l hl
  have pos : 0 < 8*l := by omega
  simpa using two_sample_minimax_lower N (8*l) (4^l) pos ω δ hω hsum hδ hsmall
    (by simpa using hscale) A hA (by simpa using h₁) (by simpa using h₂) Q hQ hQ1 T

end CriticalSliced.Blocks

/-! Admissibility of the square-root perturbations used on the separated
transport blocks. The signal contributed by a block is independent of its scale. -/
namespace CriticalSliced.Blocks
open Finset

noncomputable def amplitude (K N w : ℝ) := Real.sqrt (K*w/(2*N))/16

theorem amplitude_admissible {K N w : ℝ} (hK : 0 ≤ K) (hN : 0 < N) (hw : 0 < w)
    (h : K ≤ 128*N*w) :
    0 ≤ amplitude K N w ∧ amplitude K N w ≤ w/2 ∧
      N*(4*(amplitude K N w)^2/w)=K/128 := by
  have nn : 0 ≤ K*w/(2*N) := by positivity
  have sq := Real.sq_sqrt nn
  have s : 0 ≤ Real.sqrt (K*w/(2*N)) := Real.sqrt_nonneg _
  unfold amplitude
  refine ⟨by positivity,?_,?_⟩
  · have b : K*w/(2*N) ≤ (8*w)^2 := (div_le_iff₀ (by positivity)).mpr
        (by nlinarith only [mul_le_mul_of_nonneg_right h hw.le])
    nlinarith only [sq,b,s,hw,sq_nonneg (Real.sqrt (K*w/(2*N))-8*w),
      (sq_le_sq₀ s (show 0 ≤ 8*w by positivity)).mp (sq.trans_le b)]
  · rw [div_pow,sq]; field_simp; ring

theorem equal_block_signal {K N h D w : ℝ} (hK : 0 ≤ K) (hN : 0 < N)
    (hh : 0 < h) (balance : w*h^2=1) :
    amplitude K N w * (D*h) = D*Real.sqrt (K/(2*N))/16 := by
  have eq : K*w/(2*N)=(K/(2*N))*(1/h)^2 := by
    field_simp at *
    linear_combination K * balance
  unfold amplitude
  rw [eq,Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
  field_simp

/-- With square-root perturbations the full experiment bound requires only a
lower bound on block mass, plus its probability normalization. -/
theorem amplitude_two_sample_lower {γ : Type*} [Fintype γ] (N l : ℕ)
    (hN : 0 < N) (hl : 16 ≤ l) (ω : Fin (4^l) → ℝ)
    (hω : ∀ i, 0 < ω i) (hsum : ∑ i, ω i ≤ 1)
    (hsize : ∀ i, (8*l:ℝ) ≤ 128*(N:ℝ)*ω i)
    (A : ℝ) (hA : 0 ≤ A) (Q : γ → ℝ) (hQ : ∀ y, 0 ≤ Q y) (hQ1 : ∑ y, Q y=1)
    (T : (Fin N → Outcome (4^l)) → γ → ℝ) :
    ∃ u : Fin (4^l) → ℝ, (∀ i, |u i| ≤ 1) ∧
      3*A*(4^l)/(100*(8*l):ℝ) ≤ ∑ x, ∑ y,
        CriticalSliced.FixedSample.wordMass N (mass ω (fun i => amplitude (8*l) N (ω i)) u) x *
          Q y * |T x y-A*(∑ i, |u i|)| := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  have ok i := amplitude_admissible (by positivity : 0 ≤ (8*l:ℝ)) hp (hω i) (hsize i)
  apply calibrated_two_sample_lower N l hl ω _ hω hsum (fun i => (ok i).1) (fun i => (ok i).2.1)
    _ A hA Q hQ hQ1 T
  intro i
  rw [(ok i).2.2]
  linarith [Nat.cast_nonneg (α := ℝ) l]

end CriticalSliced.Blocks


namespace TranAtomicAxis
open MeasureTheory OMA.S_arxiv_2610_12740
open scoped ENNReal
variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- The finite experiment embedded on the line through v. -/
noncomputable def law (w : ι → ℝ≥0∞) (hw : ∑ i, w i = 1)
    (r : ι → ℝ) (v : Point d) : ProbabilityMeasure (Point d) :=
  ⟨Measure.sum (fun i => w i • Measure.dirac (r i • v)), ⟨by
    simp [hw]⟩⟩

theorem criticalMoment_axis (p : ℝ) (w : ι → ℝ≥0∞) (hw : ∑ i, w i = 1)
    (r : ι → ℝ) (v : Point d) :
    criticalMoment p (law w hw r v) =
      ∫⁻ θ, ((∑ i, w i * (ENNReal.ofReal |r i|) ^ (2*p)) *
        (ENNReal.ofReal |project θ v|) ^ (2*p)) ^ (1/2 : ℝ) ∂directionLaw d := by
  unfold criticalMoment
  apply lintegral_congr
  intro θ
  congr 1
  change (∫⁻ x, _ ∂Measure.sum _) = _
  rw [lintegral_sum_measure,tsum_fintype,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp [lintegral_smul_measure,project,real_inner_smul_right,abs_mul,
    ENNReal.ofReal_mul (abs_nonneg _),ENNReal.mul_rpow_of_ne_top (ENNReal.ofReal_ne_top) (ENNReal.ofReal_ne_top), mul_assoc]

/-- Each projected experiment keeps the finite weights and rescales the atom locations. -/
theorem map_project_axis (w : ι → ℝ≥0∞) (hw : ∑ i, w i = 1)
    (r : ι → ℝ) (v : Point d) (θ : Direction d) :
    ((law w hw r v : ProbabilityMeasure _) : Measure _).map (project θ) =
      Measure.sum (fun i => w i • Measure.dirac (r i * project θ v)) := by
  have m : Measurable (project θ) := (continuous_const.inner continuous_id).measurable
  change (Measure.sum _).map _ = _
  rw [Measure.map_sum m.aemeasurable]
  simp only [Measure.map_smul,Measure.map_dirac' m,project,real_inner_smul_right]

/-- A finite categorical draw can be mapped directly to an atom, even when
multiple labels have the same location. -/
theorem labels_to_axis [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (w : ι → ℝ≥0∞) (hw : ∑ i, w i = 1) (r : ι → ℝ) (v : Point d) :
    MeasurePreserving (fun i => r i • v) (Measure.sum fun i => w i • Measure.dirac i)
      (law w hw r v : Measure _) := by
  have m : Measurable (fun i => r i • v) := measurable_of_countable _
  refine ⟨m,?_⟩
  rw [Measure.map_sum m.aemeasurable]
  simp only [Measure.map_smul,Measure.map_dirac' m]
  rfl

/-- The exact independent two-sample law in the statement is a pushforward
of two finite categorical sample arrays. -/
theorem label_samples {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (μ ν : ProbabilityMeasure (Point d)) (f g : α → Point d)
    (hf : MeasurePreserving f P μ) (hg : MeasurePreserving g Q ν) (n m : ℕ) :
    MeasurePreserving (Prod.map (fun x i => f (x i)) (fun y j => g (y j)))
      ((Measure.pi fun _ : Fin n => P).prod (Measure.pi fun _ : Fin m => Q))
      (sampleLaw n m μ ν) := by
  unfold sampleLaw
  exact (measurePreserving_pi (α := fun _ : Fin n => α) (β := fun _ => Point d) (f := fun _ => f) (fun _ : Fin n => P) (fun _ => (μ : Measure (Point d))) (fun _ => hf)).prod
    (measurePreserving_pi (α := fun _ : Fin m => α) (β := fun _ => Point d) (f := fun _ => g) (fun _ : Fin m => Q) (fun _ => (ν : Measure (Point d))) (fun _ => hg))

/-- For a law on one axis all dimension dependence factors into the
p-th absolute angular moment shared by the projected transport cost. -/
theorem criticalMoment_axis_factor (p : ℝ) (w : ι → ℝ≥0∞) (hw : ∑ i, w i = 1)
    (r : ι → ℝ) (v : Point d) :
    criticalMoment p (law w hw r v) =
      (∑ i, w i * (ENNReal.ofReal |r i|) ^ (2*p)) ^ (1/2 : ℝ) *
      ∫⁻ θ, (ENNReal.ofReal |project θ v|) ^ p ∂directionLaw d := by
  rw [criticalMoment_axis]
  have half : 0 ≤ (1/2 : ℝ) := by norm_num
  have exponent : (2*p)*(1/2)=p := by ring
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ half,← ENNReal.rpow_mul,exponent]
  apply lintegral_const_mul
  unfold project
  fun_prop

end TranAtomicAxis

namespace TranAtomicAxis
open MeasureTheory OMA.S_arxiv_2610_12740
open scoped ENNReal

private theorem dilation_upper (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (p c : ℝ) (hp : 0 < p) :
    transportPower p (P.map (c * ·)) (Q.map (c * ·)) ≤
      (ENNReal.ofReal |c|)^p * transportPower p P Q := by
  letI : Nonempty {γ : Measure (ℝ × ℝ) // γ.fst = P ∧ γ.snd = Q} :=
    ⟨⟨P.prod Q,by simp⟩⟩
  have fin : (ENNReal.ofReal |c|)^p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top
  unfold transportPower
  rw [ENNReal.mul_iInf (by simp [fin])]
  apply le_iInf
  intro γ
  let F : ℝ × ℝ → ℝ × ℝ := fun z => (c*z.1,c*z.2)
  have m : Measurable F := by unfold F; fun_prop
  have fst : (γ.val.map F).fst = P.map (c * ·) := by
    apply Eq.trans _ (congrArg (Measure.map (c * ·)) γ.property.1)
    unfold Measure.fst
    rw [Measure.map_map measurable_fst m,Measure.map_map (by fun_prop) measurable_fst]
    rfl
  have snd : (γ.val.map F).snd = Q.map (c * ·) := by
    apply Eq.trans _ (congrArg (Measure.map (c * ·)) γ.property.2)
    unfold Measure.snd
    rw [Measure.map_map measurable_snd m,Measure.map_map (by fun_prop) measurable_snd]
    rfl
  refine (iInf_le _ (⟨γ.val.map F,fst,snd⟩ : {γ : Measure (ℝ × ℝ) // _})).trans ?_
  change (∫⁻ z : ℝ × ℝ, (ENNReal.ofReal |z.1-z.2|)^p ∂γ.val.map F) ≤ _
  rw [lintegral_map (by fun_prop) m,← lintegral_const_mul' _ _ fin]
  apply lintegral_mono
  intro z
  simp [F,← mul_sub,abs_mul,ENNReal.ofReal_mul (abs_nonneg _),ENNReal.mul_rpow_of_nonneg _ _ hp.le]

theorem transportPower_dilation (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (p c : ℝ) (hp : 0 < p) :
    transportPower p (P.map (c * ·)) (Q.map (c * ·)) =
      (ENNReal.ofReal |c|)^p * transportPower p P Q := by
  apply le_antisymm (dilation_upper P Q p c hp)
  by_cases hc : c=0
  · simp [hc,ENNReal.zero_rpow_of_pos hp]
  have m : Measurable (c * · : ℝ → ℝ) := by fun_prop
  letI := Measure.isProbabilityMeasure_map m.aemeasurable (μ := P)
  letI := Measure.isProbabilityMeasure_map m.aemeasurable (μ := Q)
  have h := dilation_upper (P.map (c * ·)) (Q.map (c * ·)) p c⁻¹ hp
  have cancel (μ : Measure ℝ) : (μ.map (c * ·)).map (c⁻¹ * ·) = μ := by
    rw [Measure.map_map (by fun_prop) m]
    simpa [Function.comp_def,← mul_assoc,hc] using Measure.map_id (μ := μ)
  rw [cancel,cancel] at h
  refine (mul_le_mul (le_refl ((ENNReal.ofReal |c|)^p)) h (by positivity) (by positivity)).trans ?_
  rw [← mul_assoc,← ENNReal.mul_rpow_of_nonneg _ _ hp.le,← ENNReal.ofReal_mul (abs_nonneg _),
    ← abs_mul,mul_inv_cancel₀ hc,abs_one,ENNReal.ofReal_one,ENNReal.one_rpow,one_mul]
end TranAtomicAxis
namespace TranAtomicAxis
open MeasureTheory OMA.S_arxiv_2610_12740
open scoped ENNReal
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {d : ℕ}

noncomputable def radialLaw (w : ι → ℝ≥0∞) (hw : ∑ i, w i = 1)
    (r : ι → ℝ) : ProbabilityMeasure ℝ :=
  ⟨Measure.sum (fun i => w i • Measure.dirac (r i)), ⟨by simp [hw]⟩⟩

private theorem project_eq_dilate (w : ι → ℝ≥0∞) (hw : ∑ i, w i = 1)
    (r : ι → ℝ) (v : Point d) (θ : Direction d) :
    ((law w hw r v : ProbabilityMeasure _) : Measure _).map (project θ) =
      ((radialLaw w hw r : ProbabilityMeasure ℝ) : Measure ℝ).map ((project θ v) * ·) := by
  rw [map_project_axis]
  change _ = (Measure.sum _).map _
  have m : Measurable (project θ v * · : ℝ → ℝ) := by fun_prop
  rw [Measure.map_sum m.aemeasurable]
  simp only [Measure.map_smul,Measure.map_dirac' m]
  simp only [mul_comm (project θ v)]

/-- For any two collinear finite laws, sliced cost and critical moment
carry exactly the same angular factor in every dimension. -/
theorem slicedPower_axis_factor (p : ℝ) (hp : 0 < p) (v : Point d)
    (w : ι → ℝ≥0∞) (hw : ∑ i, w i=1) (r : ι → ℝ)
    (t : κ → ℝ≥0∞) (ht : ∑ j, t j=1) (s : κ → ℝ) :
    slicedPower p (law w hw r v) (law t ht s v) =
      (∫⁻ θ, (ENNReal.ofReal |project θ v|)^p ∂directionLaw d) *
        transportPower p (radialLaw w hw r) (radialLaw t ht s) := by
  unfold slicedPower
  simp_rw [project_eq_dilate,transportPower_dilation _ _ _ _ hp]
  apply lintegral_mul_const
  unfold project
  fun_prop
end TranAtomicAxis

namespace TranLayer
open MeasureTheory Set OMA.S_arxiv_2610_12740
open scoped ENNReal

/-- Every increasing joint parametrization computes the exact upstream cost,
including p=1 and laws with point masses. -/
theorem transport_of_ordered {Ω : Type*} [LinearOrder Ω] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hx : Monotone X) (hy : Monotone Y) (mx : Measurable X) (my : Measurable Y)
    {p : ℝ} (hp : 1 ≤ p) :
    transportPower p (μ.map X) (μ.map Y) = ∫⁻ z, (ENNReal.ofReal |X z-Y z|)^p ∂μ := by
  letI := Measure.isProbabilityMeasure_map mx.aemeasurable (μ := μ)
  letI := Measure.isProbabilityMeasure_map my.aemeasurable (μ := μ)
  rcases hp.eq_or_lt with e|h
  · subst p
    rw [transportPower_one_eq_cdf]
    simp_rw [ENNReal.rpow_one]
    rw [absolute_cost_crossings μ mx my]
    apply lintegral_congr
    intro t
    rw [cdfLaw μ mx,cdfLaw μ my,cdf_gap_eq_crossings μ hx hy mx my]
  · rw [transportPower_eq_marginalHinges _ _ h,factorCost μ X Y h,monotoneTransportLayer μ hx hy mx my h]
    simp only [hinge_map μ X Y mx my,hinge_map μ Y X my mx]

end TranLayer

namespace TranAtomicAxis
open MeasureTheory OMA.S_arxiv_2610_12740
open scoped ENNReal
abbrev BlockRank (n : ℕ) := Fin n ×ₗ Fin 3

private noncomputable def blockMap {n : ℕ} (lo hi : Fin n → ℝ) (side : Fin n → Bool)
    (z : BlockRank n) : ℝ :=
  let j := (ofLex z).1
  let s := (ofLex z).2
  if s=0 then lo j else if s=2 then hi j else if side j then hi j else lo j

private theorem blockMap_monotone {n : ℕ} (lo hi : Fin n → ℝ) (side : Fin n → Bool)
    (within : ∀ j, lo j ≤ hi j) (between : ∀ i j, i<j → hi i ≤ lo j) :
    Monotone (blockMap lo hi side) := by
  intro x y h
  rcases Prod.Lex.le_iff.mp h with h|⟨e,h⟩
  · dsimp only [blockMap]
    split_ifs <;> first | exact between _ _ h | exact (within _).trans (between _ _ h) |
      exact (between _ _ h).trans (within _) | exact ((within _).trans (between _ _ h)).trans (within _)
  · unfold blockMap
    simp only [e]
    generalize (ofLex x).2 = s' at *
    generalize (ofLex y).2 = t' at *
    fin_cases s' <;> fin_cases t' <;> simp_all <;> split_ifs <;> simp_all

/-- An ordered block coupling has three labels per block: shared left mass,
crossing mass and shared right mass. Only the crossing label contributes. -/
theorem separated_block_cost {n : ℕ} (lo hi : Fin n → ℝ) (side : Fin n → Bool)
    (within : ∀ j, lo j ≤ hi j) (between : ∀ i j, i<j → hi i ≤ lo j)
    (w : Fin n → Fin 3 → ℝ≥0∞) (hw : ∑ j, ∑ t, w j t = 1) {p : ℝ} (hp : 1 ≤ p) :
    letI : MeasurableSpace (BlockRank n) := ⊤
    let μ : Measure (BlockRank n) := Measure.sum (fun j => Measure.sum (fun t =>
      w j t • Measure.dirac (toLex (j,t))))
    transportPower p (μ.map (blockMap lo hi side)) (μ.map (blockMap lo hi (fun j => !(side j)))) =
      ∑ j, w j 1 * (ENNReal.ofReal (hi j-lo j))^p := by
  letI : MeasurableSpace (BlockRank n) := ⊤
  intro μ
  haveI : MeasurableSingletonClass (BlockRank n) := ⟨fun _ => trivial⟩
  haveI : IsProbabilityMeasure μ := ⟨by simp [μ,hw]⟩
  rw [TranLayer.transport_of_ordered μ (blockMap_monotone _ _ _ within between)
    (blockMap_monotone _ _ _ within between) (measurable_of_countable _) (measurable_of_countable _) hp]
  simp only [μ,lintegral_sum_measure,tsum_fintype,lintegral_smul_measure,lintegral_dirac,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  have a := abs_of_nonneg (sub_nonneg.mpr (within j))
  have b := abs_of_nonpos (sub_nonpos.mpr (within j))
  have pp : 0 < p := by linarith
  cases h : side j <;> simp [Fin.sum_univ_succ,blockMap,h,a,b,neg_sub,ENNReal.zero_rpow_of_pos pp]
end TranAtomicAxis

namespace TranAtomicAxis
open MeasureTheory OMA.S_arxiv_2610_12740
open scoped ENNReal
/-- Each block has total weight m and left endpoint weight a. -/
noncomputable def blockLaw {n : ℕ} (lo hi m a : Fin n → ℝ) : Measure ℝ :=
  Measure.sum fun j => ENNReal.ofReal (a j) • Measure.dirac (lo j) +
    ENNReal.ofReal (m j-a j) • Measure.dirac (hi j)

private noncomputable def splitWeight (m a b : ℝ) (i : Fin 3) : ℝ≥0∞ :=
  ENNReal.ofReal (if i=0 then min a b else if i=2 then m-max a b else |a-b|)

private theorem splitWeight_sum {m a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (am : a ≤ m) (bm : b ≤ m) : ∑ t, splitWeight m a b t=ENNReal.ofReal m := by
  rcases le_total a b with h|h
  · simp [Fin.sum_univ_succ,splitWeight,min_eq_left h,max_eq_right h,
      abs_of_nonpos (sub_nonpos.mpr h),← ENNReal.ofReal_add,ha,hb,sub_nonneg.mpr bm,
      neg_sub,sub_nonneg.mpr h,add_assoc]
    rw [← ENNReal.ofReal_add ha (sub_nonneg.mpr am)]; congr 1; ring
  · simp [Fin.sum_univ_succ,splitWeight,min_eq_right h,max_eq_left h,
      abs_of_nonneg (sub_nonneg.mpr h),← ENNReal.ofReal_add,ha,hb,sub_nonneg.mpr am,
      sub_nonneg.mpr h,add_assoc]
    rw [← ENNReal.ofReal_add hb (sub_nonneg.mpr bm)]; congr 1; ring

private theorem collapse_three (l h m a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (am : a ≤ m) (bm : b ≤ m) (s : Bool)
    (pick : (s=true → a ≤ b) ∧ (s=false → b ≤ a)) :
    (ENNReal.ofReal (min a b) • Measure.dirac l +
      (ENNReal.ofReal |a-b| • Measure.dirac (if s then h else l) +
       ENNReal.ofReal (m-max a b) • Measure.dirac h)) =
      ENNReal.ofReal a • Measure.dirac l + ENNReal.ofReal (m-a) • Measure.dirac h := by
  cases s with
  | true =>
    have e := pick.1 rfl
    simp only [ite_true,min_eq_left e,max_eq_right e,abs_of_nonpos (sub_nonpos.mpr e),neg_sub]
    rw [← add_smul,← ENNReal.ofReal_add (sub_nonneg.mpr e) (sub_nonneg.mpr bm)]
    congr 3 <;> ring
  | false =>
    have e := pick.2 rfl
    simp only [Bool.false_eq_true,if_false,min_eq_right e,max_eq_left e,abs_of_nonneg (sub_nonneg.mpr e)]
    rw [← add_assoc,← add_smul,← ENNReal.ofReal_add hb (sub_nonneg.mpr e)]
    congr 3 <;> ring

/-- Exact cost of the finite separated two-atom blocks for every real p ≥ 1.
The two laws may have arbitrary signed imbalances and identical total
mass per block. -/
theorem transportPower_blockLaw {n : ℕ} (lo hi m a b : Fin n → ℝ)
    (within : ∀ j, lo j ≤ hi j) (between : ∀ i j, i<j → hi i ≤ lo j)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) (am : ∀ j, a j ≤ m j)
    (bm : ∀ j, b j ≤ m j) (total : ∑ j, m j = 1) {p : ℝ} (hp : 1 ≤ p) :
    transportPower p (blockLaw lo hi m a) (blockLaw lo hi m b) =
      ∑ j, ENNReal.ofReal |a j-b j| * (ENNReal.ofReal (hi j-lo j))^p := by
  classical
  let w := fun j => splitWeight (m j) (a j) (b j)
  let side := fun j => decide (a j ≤ b j)
  have hw : ∑ j, ∑ t, w j t=1 := by
    simp only [w,splitWeight_sum (ha _) (hb _) (am _) (bm _)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => (ha j).trans (am j)),total,ENNReal.ofReal_one]
  letI : MeasurableSpace (BlockRank n) := ⊤
  haveI : MeasurableSingletonClass (BlockRank n) := ⟨fun _ => trivial⟩
  let μ : Measure (BlockRank n) := Measure.sum (fun j => Measure.sum (fun t =>
    w j t • Measure.dirac (toLex (j,t))))
  have collapse (x y : Fin n → ℝ) (s : Fin n → Bool) (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j)
      (xm : ∀ j, x j ≤ m j) (ym : ∀ j, y j ≤ m j)
      (weights : ∀ i t, w i t=splitWeight (m i) (x i) (y i) t)
      (pick : ∀ j, (s j=true → x j≤y j) ∧ (s j=false → y j≤x j)) :
      μ.map (blockMap lo hi s)=blockLaw lo hi m x := by
    have meas : Measurable (blockMap lo hi s) := measurable_of_countable _
    simp only [μ,Measure.map_sum meas.aemeasurable,Measure.map_smul,Measure.map_dirac' meas,blockLaw]
    congr 1
    funext j
    rw [Measure.sum_fintype]
    have he := collapse_three (lo j) (hi j) (m j) (x j) (y j) (hx j) (hy j) (xm j) (ym j) (s j) (pick j)
    cases hs : s j <;> simp [Fin.sum_univ_succ,weights,splitWeight,blockMap,hs] at he ⊢ <;> exact he
  have left := collapse a b side ha hb am bm (fun _ _ => rfl) (by
    intro j; simp [side]; exact le_of_lt)
  have right := collapse b a (fun j => !(side j)) hb ha bm am (by
    intro i t; simp [w,splitWeight,min_comm,max_comm,abs_sub_comm]) (by
    intro j; simp [side]; exact le_of_lt)
  have cost := separated_block_cost lo hi side within between w hw hp
  change transportPower p (μ.map _) (μ.map _) = _ at cost
  rw [left,right] at cost
  simpa [w,splitWeight] using cost
end TranAtomicAxis


namespace TranAtomicAxis
open MeasureTheory OMA.S_arxiv_2610_12740 CriticalSliced.Blocks
open scoped ENNReal
private noncomputable def blockLocation {n : ℕ} (lo hi : Fin n → ℝ) : Outcome n → ℝ
  | none => 0
  | some (j,s) => if s then hi j else lo j

private theorem anchored_law {n : ℕ} (lo hi m δ u : Fin n → ℝ)
    (h : ∑ x, ENNReal.ofReal (mass m δ u x)=1) :
    (radialLaw (fun x => ENNReal.ofReal (mass m δ u x)) h (blockLocation lo hi) : Measure ℝ) =
      blockLaw (Fin.cons 0 lo) (Fin.cons 0 hi) (Fin.cons (1-∑ j,m j) m)
        (Fin.cons (1-∑ j,m j) (fun j => m j/2-δ j*u j)) := by
  change (Measure.sum _ : Measure ℝ)=Measure.sum _
  simp only [Measure.sum_fintype,Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool,
    Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,sub_self,ENNReal.ofReal_zero,zero_smul,add_zero]
  simp only [mass,blockLocation,if_true,Bool.false_eq_true,if_false,one_mul,neg_one_mul,neg_mul,← sub_eq_add_neg]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [add_comm]
  have e : m i-(m i/2-δ i*u i)=m i/2+δ i*u i := by ring
  rw [e]

/-- Exact target in the finite fixed-sample testing experiment, including
the common residual atom at the origin. -/
theorem radial_block_experiment {n : ℕ} (lo hi m δ u : Fin n → ℝ)
    (nonneg : ∀ j, 0 ≤ lo j) (within : ∀ j, lo j ≤ hi j)
    (between : ∀ i j, i<j → hi i ≤ lo j) (budget : ∑ j, m j ≤ 1)
    (hδ : ∀ j, 0 ≤ δ j) (cap : ∀ j, δ j ≤ m j/2) (hu : ∀ j, |u j| ≤ 1)
    {p : ℝ} (hp : 1 ≤ p) :
    let wt := fun (b : Fin n → ℝ) (x : Outcome n) => ENNReal.ofReal (mass m δ b x)
    ∀ (w1 : ∑ x, wt u x=1) (w0 : ∑ x, wt 0 x=1),
      transportPower p (radialLaw (wt u) w1 (blockLocation lo hi))
        (radialLaw (wt 0) w0 (blockLocation lo hi)) =
        ∑ j, ENNReal.ofReal (δ j*|u j|) * (ENNReal.ofReal (hi j-lo j))^p := by
  intro wt w1 w0
  rw [anchored_law lo hi m δ u w1,anchored_law lo hi m δ 0 w0]
  let R := 1-∑ j, m j
  have hR : 0 ≤ R := sub_nonneg.mpr budget
  have le (j) : |δ j*u j| ≤ m j/2 := by
    rw [abs_mul,abs_of_nonneg (hδ j)]
    exact (mul_le_mul_of_nonneg_left (hu j) (hδ j)).trans (by simpa using cap j)
  have half j : 0 ≤ m j/2 := (hδ j).trans (cap j)
  rw [transportPower_blockLaw]
  · simp [Fin.sum_univ_succ,wt,abs_mul,abs_of_nonneg (hδ _),abs_sub_comm,abs_neg]
  · intro j; refine Fin.cases (by simp) (fun i => ?_) j; simpa using within i
  · intro i; refine Fin.cases ?_ (fun a => ?_) i
    · intro j; refine Fin.cases (by simp) (fun b _ => ?_) j; simpa using nonneg b
    · intro j; refine Fin.cases (by simp) (fun b h => ?_) j
      exact between a b (Fin.succ_lt_succ_iff.mp h)
  · intro i; refine Fin.cases hR (fun j => ?_) i
    exact sub_nonneg.mpr ((le_abs_self _).trans (le j))
  · intro i; refine Fin.cases hR (fun j => ?_) i; simpa using half j
  · intro i; refine Fin.cases le_rfl (fun j => ?_) i
    have q := (abs_le.mp (le j)).1
    change m j/2-δ j*u j ≤ m j
    linarith
  · intro i; refine Fin.cases le_rfl (fun j => ?_) i
    simp only [Pi.zero_apply,mul_zero,sub_zero,Fin.cons_succ]; linarith [half j]
  · simp [Fin.sum_univ_succ]
  · exact hp
end TranAtomicAxis


namespace TranAtomicAxis
open MeasureTheory OMA.S_arxiv_2610_12740
open scoped ENNReal
/-- The same geometric projection factor multiplies the moment budget and the
transport signal. It can be divided out in every positive dimension. -/
theorem angular_factor_bounds {d : ℕ} (v : Direction d) {p : ℝ} (hp : 0 < p) :
    0 < (∫⁻ θ, (ENNReal.ofReal |project θ (v:Point d)|)^p ∂directionLaw d) ∧
    (∫⁻ θ, (ENNReal.ofReal |project θ (v:Point d)|)^p ∂directionLaw d) ≤ 1 := by
  let σ := (volume : Measure (Point d)).toSphere
  have full : σ Set.univ ≠ 0 := isOpen_univ.measure_ne_zero σ ⟨v,Set.mem_univ _⟩
  have prob : directionLaw d Set.univ = 1 := by
    change ( (σ Set.univ)⁻¹ • σ) Set.univ=1
    simp [Measure.smul_apply,ENNReal.inv_mul_cancel full (measure_ne_top _ _)]
  let F := fun θ : Direction d => (ENNReal.ofReal |project θ (v:Point d)|)^p
  have ct : Continuous F := by
    exact ENNReal.continuous_rpow_const.comp (ENNReal.continuous_ofReal.comp
      (show Continuous (fun θ : Direction d => |project θ (v:Point d)|) by unfold project; fun_prop))
  have nv (θ : Direction d) : ‖(θ:Point d)‖=1 := by simpa [Metric.mem_sphere] using θ.property
  have one : F v=1 := by simp [F,project,real_inner_self_eq_norm_sq,nv]
  constructor
  · change 0 < ∫⁻ θ, F θ ∂((σ Set.univ)⁻¹ • σ)
    rw [lintegral_smul_measure]
    refine ENNReal.mul_pos_iff.mpr ⟨ENNReal.inv_pos.mpr (measure_ne_top _ _),?_⟩
    by_contra! h
    have ae := (lintegral_eq_zero_iff ct.measurable).mp (le_antisymm h bot_le)
    have all := Measure.eq_of_ae_eq ae ct continuous_const
    have atv := congrFun all v
    simp [one] at atv
  · calc
      _ ≤ ∫⁻ _ : Direction d, (1:ℝ≥0∞) ∂directionLaw d := by
        apply lintegral_mono; intro θ
        have bound : |project θ (v:Point d)| ≤ 1 := by
          simpa [project,nv] using abs_real_inner_le_norm (θ:Point d) (v:Point d)
        exact (ENNReal.rpow_le_rpow (by simpa using ENNReal.ofReal_le_ofReal bound) hp.le).trans_eq (ENNReal.one_rpow p)
      _ = 1 := by simp [prob]
end TranAtomicAxis


namespace TranAtomicAxis
open MeasureTheory OMA.S_arxiv_2610_12740 CriticalSliced.FixedSample
open scoped ENNReal

private noncomputable def atomWeights {α : Type*} [Fintype α] [MeasurableSpace α]
    (q : α → ℝ) : Measure α := Measure.sum (fun i => ENNReal.ofReal (q i) • Measure.dirac i)

theorem normalized_atoms {α : Type*} [Fintype α] (q : α → ℝ) (hq : ∀ i, 0 ≤ q i)
    (h : ∑ i, q i=1) : ∑ i, ENNReal.ofReal (q i)=1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hq i),h,ENNReal.ofReal_one]

private theorem atomWeights_single {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (q : α → ℝ) (j : α) :
    atomWeights q {j}=ENNReal.ofReal (q j) := by
  classical
  simp [atomWeights,Measure.sum_apply,Measure.smul_apply,Measure.dirac_apply,Set.indicator_apply]

/-- Exact fixed-sample risk on the finite experiment embedded on an axis.
Different labels may map to the same point. -/
theorem sample_loss_sum {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {d : ℕ} (n m : ℕ) (q t : α → ℝ) (hq : ∀ i, 0 ≤ q i) (ht : ∀ i, 0 ≤ t i)
    (Q : ∑ i, ENNReal.ofReal (q i)=1) (H : ∑ i, ENNReal.ofReal (t i)=1)
    (r s : α → ℝ) (v : Point d) (T : Sample d n m → ℝ) (mT : Measurable T) (a : ℝ) :
    (∫⁻ z, ENNReal.ofReal |T z-a| ∂sampleLaw n m (law _ Q r v) (law _ H s v)) =
      ENNReal.ofReal (∑ x, ∑ y, wordMass n q x * wordMass m t y *
        |T ((fun i => r (x i) • v),(fun i => s (y i) • v))-a|) := by
  classical
  letI : IsProbabilityMeasure (atomWeights q) := ⟨by simp [atomWeights,Q]⟩
  letI : IsProbabilityMeasure (atomWeights t) := ⟨by simp [atomWeights,H]⟩
  let h := label_samples (atomWeights q) (atomWeights t) _ _ _ _
    (labels_to_axis _ Q r v) (labels_to_axis _ H s v) n m
  rw [← h.lintegral_comp (show Measurable (fun z => ENNReal.ofReal |T z-a|) by fun_prop),
    lintegral_fintype,Fintype.sum_prod_type]
  have pos {k : ℕ} (u : α → ℝ) (hu : ∀ i, 0 ≤ u i) (x : Fin k → α) :
      0 ≤ wordMass k u x := Finset.prod_nonneg (fun i _ => hu _)
  rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => Finset.sum_nonneg
    (fun y _ => mul_nonneg (mul_nonneg (pos q hq x) (pos t ht y)) (abs_nonneg _)))]
  apply Finset.sum_congr rfl; intro x _
  rw [ENNReal.ofReal_sum_of_nonneg (fun y _ => mul_nonneg (mul_nonneg (pos q hq x) (pos t ht y)) (abs_nonneg _))]
  apply Finset.sum_congr rfl; intro y _
  rw [ENNReal.ofReal_mul (mul_nonneg (pos q hq x) (pos t ht y)),ENNReal.ofReal_mul (pos q hq x)]
  simp only [← Set.singleton_prod_singleton,Measure.prod_prod,Measure.pi_singleton,
    atomWeights_single,wordMass,ENNReal.ofReal_prod_of_nonneg (fun i _ => hq (x i)),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => ht (y i)),Prod.map_apply]
  ac_rfl
end TranAtomicAxis


namespace TranAtomicAxis
open MeasureTheory OMA.S_arxiv_2610_12740 CriticalSliced.FixedSample CriticalSliced.Blocks
open scoped ENNReal
/-- Embed the calibrated testing lower bound directly into the minimax risk.
The geometric hypotheses are the moment budget and the value of the
functional on the chosen finite laws. -/
theorem minimax_lower_from_blocks {d : ℕ} (N M l : ℕ) (hN : 0<N) (hl : 16≤l)
    (p b A : ℝ) (hA : 0≤A) (v : Point d) (r : Outcome (4^l) → ℝ)
    (ω : Fin (4^l) → ℝ) (hω : ∀ i, 0<ω i) (budget : ∑ i, ω i≤1)
    (size : ∀ i, (8*l:ℝ)≤128*N*ω i) :
    let δ := fun i => amplitude (8*l) N (ω i)
    let q := mass ω δ
    ∀ (norm : ∀ u, (∀ i, |u i|≤1) → ∑ z, ENNReal.ofReal (q u z)=1),
    let μ := fun u (h : ∀ i, |u i|≤1) => law _ (norm u h) r v
    let hz : ∀ i : Fin (4^l), |(0 : Fin (4^l) → ℝ) i| ≤ 1 := by simp
    (∀ u h, criticalMoment p (μ u h) ≤ ENNReal.ofReal b) →
    (∀ u h, (slicedPower p (μ u h) (μ 0 hz)).toReal=A*∑ i, |u i|) →
    ENNReal.ofReal (3*A*(4^l)/(100*(8*l):ℝ)) ≤ minimaxRisk d N M p b := by
  classical
  letI : MeasurableSpace (Outcome (4^l)) := ⊤
  letI : MeasurableSingletonClass (Outcome (4^l)) := ⟨fun _ => trivial⟩
  intro δ q norm μ hz moments target
  have hp : 0<(N:ℝ) := by exact_mod_cast hN
  have adm i := amplitude_admissible (by positivity : 0≤(8*l:ℝ)) hp (hω i) (size i)
  have pos u (hu : ∀ i, |u i|≤1) : ∀ z, 0≤q u z :=
    mass_nonneg budget (fun i => (adm i).1) (fun i => (adm i).2.1) hu
  let Q := wordMass M (q 0)
  have hQ y : 0≤Q y := Finset.prod_nonneg (fun i _ => pos 0 hz (y i))
  have sumQ : ∑ y, Q y=1 := by
    change (∑ y : Fin M → Outcome (4^l), ∏ i, q 0 (y i))=1
    rw [word_sum,show ∑ z, q 0 z=1 from mass_sum _ _ _,one_pow]
  unfold minimaxRisk
  apply le_iInf; intro T
  let estimator := fun (x : Fin N → Outcome (4^l)) (y : Fin M → Outcome (4^l)) =>
    T.val ((fun i => r (x i) • v),(fun i => r (y i) • v))
  obtain ⟨u,hu,h⟩ := amplitude_two_sample_lower N l hN hl ω hω budget size A hA Q hQ sumQ estimator
  apply le_iSup_of_le ⟨μ u hu,moments u hu⟩
  apply le_iSup_of_le ⟨μ 0 hz,moments 0 hz⟩
  change _ ≤ ∫⁻ z, ENNReal.ofReal |T.val z-(slicedPower p (μ u hu) (μ 0 hz)).toReal|
    ∂sampleLaw N M (μ u hu) (μ 0 hz)
  rw [target u hu,sample_loss_sum N M (q u) (q 0) (pos _ hu) (pos _ hz) (norm _ hu) (norm _ hz) r r v T.val T.property]
  exact ENNReal.ofReal_le_ofReal h
end TranAtomicAxis


namespace TranAtomicAxis
open MeasureTheory OMA.S_arxiv_2610_12740 CriticalSliced.Blocks
open scoped ENNReal
/-- The radial moment budget uses only each block's total mass and its
outer radius, uniformly over all perturbations of the two atom weights. -/
theorem block_moment_budget {n d : ℕ} (lo hi ω δ u : Fin n → ℝ) (p : ℝ) (hp : 0<p)
    (v : Point d) (lo0 : ∀ i, 0≤lo i) (order : ∀ i, lo i≤hi i)
    (budget : ∑ i, ω i≤1) (hδ : ∀ i, 0≤δ i) (cap : ∀ i, δ i≤ω i/2)
    (hu : ∀ i, |u i|≤1) (h : ∑ z, ENNReal.ofReal (mass ω δ u z)=1) :
    criticalMoment p (law _ h (blockLocation lo hi) v) ≤
      (∑ i, ENNReal.ofReal (ω i) * (ENNReal.ofReal (hi i))^(2*p))^(1/2:ℝ) *
        ∫⁻ θ, (ENNReal.ofReal |project θ v|)^p ∂directionLaw d := by
  rw [criticalMoment_axis_factor]
  apply mul_le_mul_of_nonneg_right _ bot_le
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  simp only [Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool]
  have z : (ENNReal.ofReal |blockLocation lo hi none|)^(2*p)=0 := by
    simp [blockLocation,ENNReal.zero_rpow_of_pos (show 0<2*p by positivity)]
  rw [z,mul_zero,zero_add]
  apply Finset.sum_le_sum
  intro i _
  let a := mass ω δ u (some (i,true))
  let b := mass ω δ u (some (i,false))
  have ha : 0≤a := mass_nonneg budget hδ cap hu _
  have hb : 0≤b := mass_nonneg budget hδ cap hu _
  have ab : a+b=ω i := by simp [a,b,mass]; ring
  have bound : (ENNReal.ofReal (lo i))^(2*p) ≤ (ENNReal.ofReal (hi i))^(2*p) :=
    ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (order i)) (by positivity)
  simp only [blockLocation,if_true,Bool.false_eq_true,if_false,
    abs_of_nonneg (lo0 i),abs_of_nonneg ((lo0 i).trans (order i))]
  rw [← ab,ENNReal.ofReal_add ha hb,add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left bound bot_le)
end TranAtomicAxis


namespace TranAtomicAxis
open MeasureTheory OMA.S_arxiv_2610_12740 CriticalSliced.Blocks
open scoped ENNReal
/-- The critical fixed-sample minimax lower bound from separated pairs.
The hypotheses involve only their masses, radii, and the angular factor. -/
theorem separated_minimax_lower {d : ℕ} (N M l : ℕ) (hN : 0<N) (hl : 16≤l)
    (p b D : ℝ) (hp : 1≤p) (hD : 0≤D) (v : Direction d)
    (lo hi ω : Fin (4^l) → ℝ) (hω : ∀ i, 0<ω i) (budget : ∑ i, ω i≤1)
    (size : ∀ i, (8*l:ℝ)≤128*N*ω i) (lo0 : ∀ i, 0≤lo i)
    (within : ∀ i, lo i≤hi i) (between : ∀ i j, i<j → hi i≤lo j) :
    let δ := fun i => amplitude (8*l) N (ω i)
    let F := ∫⁻ θ, (ENNReal.ofReal |project θ (v:Point d)|)^p ∂directionLaw d
    (∀ i, δ i * (hi i-lo i)^p=D) →
    (∑ i, ENNReal.ofReal (ω i)*(ENNReal.ofReal (hi i))^(2*p))^(1/2:ℝ)*F ≤ ENNReal.ofReal b →
    ENNReal.ofReal (3*(F.toReal*D)*(4^l)/(100*(8*l):ℝ)) ≤ minimaxRisk d N M p b := by
  classical
  intro δ F gaps moment
  have p0 : 0<p := by linarith
  have nd : 0<(N:ℝ) := by exact_mod_cast hN
  have adm i := amplitude_admissible (by positivity : 0 ≤ (8*l:ℝ)) nd (hω i) (size i)
  have hn i : 0 ≤ δ i := (adm i).1
  have hc i : δ i ≤ ω i/2 := (adm i).2.1
  let norm := fun (u : Fin (4^l) → ℝ) (hu : ∀ i, |u i|≤1) =>
    normalized_atoms _ (mass_nonneg budget hn hc hu) (mass_sum ω δ u)
  apply minimax_lower_from_blocks N M l hN hl p b (F.toReal*D) (mul_nonneg ENNReal.toReal_nonneg hD)
    (v:Point d) (blockLocation lo hi) ω hω budget size norm
  · intro u hu
    exact (block_moment_budget lo hi ω δ u p p0 _ lo0 within budget hn hc hu _).trans moment
  · intro u hu
    rw [slicedPower_axis_factor p p0,radial_block_experiment lo hi ω δ u lo0 within between budget hn hc hu hp]
    change (F * ∑ j, ENNReal.ofReal (δ j*|u j|)*(ENNReal.ofReal (hi j-lo j))^p).toReal=_
    have term j : ENNReal.ofReal (δ j*|u j|)*(ENNReal.ofReal (hi j-lo j))^p=
        ENNReal.ofReal (D*|u j|) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.mpr (within j)) p0.le,
        ← ENNReal.ofReal_mul (mul_nonneg (hn j) (abs_nonneg _))]
      congr 1; rw [← gaps j]; ring
    simp_rw [term]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg hD (abs_nonneg _)),
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (Finset.sum_nonneg (fun j _ => mul_nonneg hD (abs_nonneg _))),
      ← Finset.mul_sum,mul_assoc]
end TranAtomicAxis


namespace CriticalSliced.PoissonBlock
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
/-- Replacing the deterministic Fourier cutoff by its data-dependent value
costs a bounded second moment after taking reciprocals. -/
theorem sqrt_increment_sq {x s K : ℝ} (x0 : 0 ≤ x) (s0 : 0 ≤ s) (K0 : 0 < K) :
    (Real.sqrt (x+K)-Real.sqrt (s+K))^2  ≤  (x-s)^2/(s+K) := by
  have pos : 0 < s+K := by linarith
  have ax := Real.sq_sqrt (show 0 ≤ x+K by linarith)
  have hsqrt := Real.sq_sqrt pos.le
  let X := Real.sqrt (x+K)
  let S := Real.sqrt (s+K)
  have e : (X-S)*(X+S)=x-s := by dsimp [X,S]; nlinarith
  have h : s+K  ≤  (X+S)^2 := by
    change s+K  ≤  (Real.sqrt (x+K)+Real.sqrt (s+K))^2
    nlinarith [Real.sqrt_nonneg (x+K),mul_nonneg (Real.sqrt_nonneg (x+K)) (Real.sqrt_nonneg (s+K))]
  apply (le_div_iff₀ pos).mpr
  calc
    _  ≤  (X-S)^2*(X+S)^2 := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by rw [← mul_pow,e]

theorem cutoff_mean_square {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ) {s K : ℝ} (hX : ∀ x, 0 ≤ X x) (hs : 0 ≤ s) (hK : 0 < K)
    (moment : ∫⁻ x, ENNReal.ofReal ((X x-s)^2) ∂μ = ENNReal.ofReal s) :
    (∫⁻ x, ENNReal.ofReal ((Real.sqrt (X x+K)-Real.sqrt (s+K))^2) ∂μ)
       ≤  ENNReal.ofReal (s/(s+K)) := by
  have hp : 0 < s+K := by linarith
  calc
    _  ≤  ∫⁻ x, ENNReal.ofReal ((X x-s)^2/(s+K)) ∂μ := lintegral_mono
      (fun x => ENNReal.ofReal_le_ofReal (sqrt_increment_sq (hX x) hs hK))
    _ = _ := by
      simp_rw [div_eq_mul_inv,ENNReal.ofReal_mul (sq_nonneg _)]
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,moment,ENNReal.ofReal_mul hs]
/-- Uniform exponential envelope for the empirical cutoff correction, also
for a zero Poisson rate. -/
theorem poisson_cutoff_envelope (s : ℝ≥0) {η K : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) (hK : 0 < K) :
    (∫ n : ℕ, Real.exp ((n:ℝ)*(η*K/((s:ℝ)+K))) ∂poissonMeasure s)  ≤  Real.exp (2*η*K) := by
  let a := η*K/((s:ℝ)+K)
  have den : 0 < (s:ℝ)+K := by positivity
  have nonneg : 0 ≤ a := by dsimp [a]; positivity
  have small : a ≤ 1 := by
    apply (div_le_iff₀ den).mpr
    nlinarith [mul_le_mul_of_nonneg_right hη1 hK.le,s.property]
  have le : Real.exp a-1  ≤  2*a := by
    have b := Real.abs_exp_sub_one_le (x:=a) (by rwa [abs_of_nonneg nonneg])
    exact (le_abs_self _).trans (by simpa [abs_of_nonneg nonneg] using b)
  have cap : (s:ℝ)*a  ≤  η*K := by
    dsimp [a]; rw [← mul_div_assoc, div_le_iff₀ den]
    nlinarith [mul_nonneg (mul_nonneg hη hK.le) hK.le]
  change (∫ n : ℕ, Real.exp ((n:ℝ)*a) ∂poissonMeasure s)  ≤  _
  simp_rw [Real.exp_nat_mul]
  rw [integral_power,Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left le s.property]

end CriticalSliced.PoissonBlock


namespace CriticalSliced.Blocks
/-- Squared inverse powers of the radii balance both the mass budget and
the powered transport signal of a dyadic pair. -/
noncomputable def shellMass (p : ℝ) (j : ℕ) : ℝ :=
  (((2:ℝ)^(j+1))^p)⁻¹^2

theorem shell_mass_budget (p : ℝ) (hp : 1≤p) (L : ℕ) :
    (∑ i : Fin L, shellMass p i.val) ≤ 1 := by
  have pt (j : ℕ) : shellMass p j ≤ (1/2:ℝ)^(j+1) := by
    let r := (2:ℝ)^(j+1)
    have hr : 1 ≤ r := one_le_pow₀ (by norm_num : (1:ℝ)≤2)
    have rp : r ≤ r^p := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hr hp
    have big : 1 ≤ r^p := hr.trans rp
    have pos : 0<r^p := by linarith
    change (r^p)⁻¹^2 ≤ _
    rw [inv_pow,one_div,inv_pow]
    apply inv_anti₀ (by positivity)
    change r ≤ (r^p)^2
    nlinarith [mul_nonneg (sub_nonneg.mpr big) (le_of_lt pos)]
  have series (n : ℕ) : (∑ j : Fin n, (1/2:ℝ)^(j.val+1)) + (1/2:ℝ)^n=1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc,Fin.val_last,pow_succ (1/2:ℝ) n]
      linarith
  exact (Finset.sum_le_sum (fun j _ => pt j.val)).trans (by linarith [series L,pow_nonneg (by norm_num : (0:ℝ)≤1/2) L])

theorem shell_signal (N : ℕ) (hN : 0<N) (K p B : ℝ) (hK : 0≤K) (hB : 0≤B) (j : ℕ) :
    amplitude K N (shellMass p j) * (B*(2:ℝ)^(j+1))^p =
      B^p*Real.sqrt (K/(2*N))/16 := by
  rw [Real.mul_rpow hB (by positivity)]
  apply equal_block_signal hK (by exact_mod_cast hN) (by positivity)
  unfold shellMass
  field_simp

theorem shell_moment (p B : ℝ) (hB : 0≤B) (j : ℕ) :
    shellMass p j * (2*B*(2:ℝ)^(j+1))^(2*p)=(2*B)^(2*p) := by
  let r := (2:ℝ)^(j+1)
  have hr : 0<r := by dsimp [r]; positivity
  change (r^p)⁻¹^2*(2*B*r)^(2*p)=_
  rw [Real.mul_rpow (by positivity) hr.le, mul_comm (2:ℝ) p, Real.rpow_mul hr.le,
    Real.rpow_two]
  field_simp
end CriticalSliced.Blocks


namespace TranAtomicAxis
open MeasureTheory OMA.S_arxiv_2610_12740 CriticalSliced.Blocks
open scoped ENNReal
/-- Explicit dyadic family. Every condition is now scalar and independent
of the estimator. The second sample can have arbitrary size. -/
theorem dyadic_minimax_lower {d : ℕ} (N M l : ℕ) (hN : 0<N) (hl : 16≤l)
    (p b B : ℝ) (hp : 1≤p) (hB : 0 ≤ B) (v : Direction d)
    (size : ∀ i : Fin (4^l), (8*l:ℝ)≤128*N*shellMass p i.val) :
    let F := ∫⁻ θ, (ENNReal.ofReal |project θ (v:Point d)|)^p ∂directionLaw d
    ((4^l:ℝ≥0∞)*ENNReal.ofReal ((2*B)^(2*p)))^(1/2:ℝ)*F ≤ ENNReal.ofReal b →
    ENNReal.ofReal (3*(F.toReal*(B^p*Real.sqrt ((8*l:ℝ)/(2*N))/16))*(4^l)/(100*(8*l):ℝ))
      ≤ minimaxRisk d N M p b := by
  intro F moment
  let R := fun i : Fin (4^l) => (2:ℝ)^(i.val+1)
  let lo := fun i => B*R i
  let hi := fun i => 2*B*R i
  have R0 i : 0<R i := by dsimp [R]; positivity
  have ord i : lo i ≤ hi i := by dsimp [lo,hi]; nlinarith [mul_nonneg hB (R0 i).le]
  have gap i : hi i-lo i= B*R i := by dsimp [hi,lo]; ring
  have sep i j (h : i<j) : hi i ≤ lo j := by
    have steps : i.val+1+1 ≤ j.val+1 := by omega
    have power := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) steps
    calc
      hi i = B*((2:ℝ)^(i.val+1+1)) := by dsimp [hi,R]; rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left power hB
  apply separated_minimax_lower N M l hN hl p b _ hp (by positivity) v lo hi
    (fun i => shellMass p i.val) (fun i => by unfold shellMass; positivity)
    (shell_mass_budget p hp _) size (fun i => mul_nonneg hB (R0 i).le) ord sep
  · intro i; rw [gap]
    exact shell_signal N hN _ p B (by positivity) hB i.val
  · have term (i : Fin (4^l)) : ENNReal.ofReal (shellMass p i.val)*(ENNReal.ofReal (hi i))^(2*p) =
        ENNReal.ofReal ((2*B)^(2*p)) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (show 0≤hi i by dsimp [hi]; positivity) (by positivity),
        ← ENNReal.ofReal_mul (show 0 ≤ shellMass p i.val by unfold shellMass; positivity)]
      exact congrArg ENNReal.ofReal (shell_moment p B hB i.val)
    simp only [term,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact moment
end TranAtomicAxis


namespace CriticalSliced.PoissonBlock
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
/-- Second centered moment of the total Poisson count in the exact form
needed for the data-dependent cutoff. -/
theorem poisson_centered_second (s : ℝ≥0) :
    (∫⁻ n : ℕ, ENNReal.ofReal (((n:ℝ)-s)^2) ∂poissonMeasure s)=ENNReal.ofReal s := by
  let w := fun n : ℕ => Real.exp (-(s:ℝ))*(s:ℝ)^n/n.factorial
  have w0 n : 0≤w n := by dsimp [w]; positivity
  have base : HasSum w 1 := hasSum_one_poissonMeasure s
  have recur (n : ℕ) : (n+1:ℝ)*w (n+1)=s*w n := by
    dsimp [w]; rw [Nat.factorial_succ,pow_succ]; push_cast
    field_simp
  have first : HasSum (fun n : ℕ => (n:ℝ)*w n) (s:ℝ) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one,Nat.cast_zero,zero_mul,sub_zero,Nat.cast_add,Nat.cast_one,recur]
    simpa using base.mul_left (s:ℝ)
  have second : HasSum (fun n : ℕ => ((n:ℝ)*((n:ℝ)-1))*w n) ((s:ℝ)^2) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one,Nat.cast_zero,zero_mul,sub_zero,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    convert! first.mul_left (s:ℝ) using 1 <;> try rfl
    · funext n
      calc
        _ = (n:ℝ)*((n+1)*w (n+1)) := by ring
        _ = _ := by rw [recur]; ring
    · ring
  have centered : HasSum (fun n : ℕ => (((n:ℝ)-s)^2)*w n) (s:ℝ) := by
    convert! ((second.add first).sub (first.mul_left (2*(s:ℝ)))).add (base.mul_left ((s:ℝ)^2)) using 1 <;> try rfl
    · funext n; ring
    · ring
  rw [lintegral_countable' _]
  simp only [poissonMeasure_singleton,← ENNReal.ofReal_mul (sq_nonneg _)]
  change (∑' n : ℕ, ENNReal.ofReal ((((n:ℝ)-s)^2)*w n))=_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (sq_nonneg _) (w0 n)) centered.summable,
    centered.tsum_eq]
/-- The observed total count can replace its expected value in the
reciprocal cutoff with uniformly bounded mean square error. -/
theorem poisson_sqrt_cutoff (s : ℝ≥0) {K : ℝ} (hK : 0 < K) :
    (∫⁻ n : ℕ, ENNReal.ofReal ((Real.sqrt ((n:ℝ)+K)-Real.sqrt ((s:ℝ)+K))^2)
      ∂poissonMeasure s) ≤ ENNReal.ofReal ((s:ℝ)/((s:ℝ)+K)) :=
  cutoff_mean_square (poissonMeasure s) (fun n => (n:ℝ)) (fun n => Nat.cast_nonneg n)
    s.property hK (poisson_centered_second s)
end CriticalSliced.PoissonBlock


namespace TranAtomicAxis
open MeasureTheory OMA.S_arxiv_2610_12740 CriticalSliced.Blocks
open scoped ENNReal
/-- After choosing the radial scale, the sphere factor cancels exactly.
Only the scalar sample-size requirement for the rarest block remains. -/
theorem dimension_free_block_lower {d : ℕ} (N M l : ℕ) (hN : 0<N) (hl : 16≤l)
    (p b : ℝ) (hp : 1≤p) (hb : 0<b) (v : Direction d)
    (size : ∀ i : Fin (4^l), (8*l:ℝ)≤128*N*shellMass p i.val) :
    let L := (4:ℝ)^l
    let A := b / ((2:ℝ)^p * Real.sqrt L) * Real.sqrt ((8*l:ℝ)/(2*N))/16
    ENNReal.ofReal (3*A*L/(100*(8*l):ℝ)) ≤ minimaxRisk d N M p b := by
  intro L A
  let F := ∫⁻ θ, (ENNReal.ofReal |project θ (v:Point d)|)^p ∂directionLaw d
  have p0 : 0<p := by linarith
  have bounds := angular_factor_bounds v p0
  have finite : F≠⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top bounds.2
  have pos : 0<F.toReal := ENNReal.toReal_pos bounds.1.ne' finite
  have lp : 0<L := by dsimp [L]; positivity
  let c := b/(F.toReal*Real.sqrt L)
  have cp : 0<c := by dsimp [c]; positivity
  let B := c^(1/p)/2
  have Bp : 0<B := by dsimp [B]; positivity
  have scale : (2*B)^p=c := by
    rw [show 2*B=c^(1/p) by dsimp [B]; ring,← Real.rpow_mul cp.le]
    simp [p0.ne']
  have twice : (2*B)^(2*p)=c^2 := by
    rw [mul_comm (2:ℝ) p,Real.rpow_mul (by positivity),Real.rpow_two,scale]
  have norm : F.toReal*B^p=b/((2:ℝ)^p*Real.sqrt L) := by
    rw [Real.mul_rpow (by norm_num) Bp.le] at scale
    have two : 0<(2:ℝ)^p := by positivity
    have den := Real.sqrt_pos.mpr lp
    dsimp [c] at scale
    field_simp at scale ⊢
    nlinarith [scale]
  have enL : (4^l:ℝ≥0∞)=ENNReal.ofReal L := by simp [L,ENNReal.ofReal_pow]
  have mom : ((4^l:ℝ≥0∞)*ENNReal.ofReal ((2*B)^(2*p)))^(1/2:ℝ)*F ≤ ENNReal.ofReal b := by
    rw [twice,enL,← ENNReal.ofReal_mul lp.le,ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← ENNReal.ofReal_toReal finite,← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.sqrt_eq_rpow,Real.sqrt_mul lp.le,Real.sqrt_sq cp.le]
    dsimp [c]
    have den := Real.sqrt_pos.mpr lp
    field_simp
    nlinarith
  have result := dyadic_minimax_lower N M l hN hl p b B hp Bp.le v size mom
  have amp : F.toReal*(B^p*Real.sqrt ((8*l:ℝ)/(2*N))/16)=A := by
    dsimp [A]; rw [← norm]; ring
  exact amp ▸ result
end TranAtomicAxis

namespace OMA.S_arxiv_2610_12740
open MeasureTheory
open scoped ENNReal

private theorem transportPower_swap_le (p : ℝ) (μ ν : Measure ℝ) :
    transportPower p μ ν ≤ transportPower p ν μ := by
  unfold transportPower
  apply le_iInf
  intro γ
  let δ := γ.val.map Prod.swap
  have hf : δ.fst = μ := by
    unfold δ Measure.fst
    rw [Measure.map_map measurable_fst measurable_swap]
    exact γ.property.2
  have hs : δ.snd = ν := by
    unfold δ Measure.snd
    rw [Measure.map_map measurable_snd measurable_swap]
    exact γ.property.1
  apply iInf_le_of_le ⟨δ,hf,hs⟩
  dsimp only [Subtype.coe_mk,δ]
  rw [lintegral_map (by fun_prop) measurable_swap]
  exact le_of_eq (lintegral_congr (fun z => by simp [abs_sub_comm z.2 z.1]))

/-- Symmetry of the cost as defined by the infimum over projected couplings. -/
theorem transportPower_swap (p : ℝ) (μ ν : Measure ℝ) :
    transportPower p μ ν = transportPower p ν μ :=
  le_antisymm (transportPower_swap_le p μ ν) (transportPower_swap_le p ν μ)

/-- Reversing the laws preserves the sphere-averaged target. -/
theorem slicedPower_swap {d : ℕ} (p : ℝ) (μ ν : ProbabilityMeasure (Point d)) :
    slicedPower p μ ν = slicedPower p ν μ :=
  lintegral_congr (fun _ => transportPower_swap p _ _)

private theorem minimaxRisk_swap_le (d n m : ℕ) (p b : ℝ) :
    minimaxRisk d n m p b ≤ minimaxRisk d m n p b := by
  unfold minimaxRisk
  apply le_iInf
  intro T
  apply iInf_le_of_le ⟨T.val ∘ Prod.swap,T.property.comp measurable_swap⟩
  apply iSup_le
  intro μ
  apply iSup_le
  intro ν
  apply le_iSup_of_le ν
  apply le_iSup_of_le μ
  rw [slicedPower_swap p μ.val ν.val]
  let f : Sample d m n → ℝ≥0∞ := fun z => ENNReal.ofReal |T.val z - (slicedPower p ν.val μ.val).toReal|
  have hT := T.property
  have hf : Measurable f := by dsimp [f]; fun_prop
  exact le_of_eq ((Measure.measurePreserving_swap (μ := Measure.pi fun _ : Fin n => (μ.val : Measure (Point d)))
    (ν := Measure.pi fun _ : Fin m => (ν.val : Measure (Point d)))).lintegral_comp hf)

/-- Swapping samples and their sizes preserves the original minimax risk. -/
theorem minimaxRisk_swap (d n m : ℕ) (p b : ℝ) :
    minimaxRisk d n m p b = minimaxRisk d m n p b :=
  le_antisymm (minimaxRisk_swap_le d n m p b) (minimaxRisk_swap_le d m n p b)

end OMA.S_arxiv_2610_12740

namespace TranAtomicAxis
open OMA.S_arxiv_2610_12740 CriticalSliced.Blocks
open scoped ENNReal

/-- Round a real number of shells down to a power of four, losing at most
a factor four. The lower threshold is exactly what the block lemma uses. -/
theorem select_shell_count {x : ℝ} (hx : (4:ℝ)^16 ≤ x) :
    ∃ l : ℕ, 16 ≤ l ∧ (4:ℝ)^l ≤ x ∧ x ≤ 4*(4:ℝ)^l := by
  let q := ⌊x⌋₊
  have hq : 4^16 ≤ q := Nat.le_floor (by exact_mod_cast hx)
  have hq0 : q ≠ 0 := by omega
  refine ⟨Nat.log 4 q,(Nat.le_log_iff_pow_le (by decide) hq0).mpr hq,?_,?_⟩
  · have h := Nat.pow_log_le_self 4 hq0
    exact (show (4:ℝ)^Nat.log 4 q ≤ q by exact_mod_cast h).trans (Nat.floor_le (by linarith [show (0:ℝ) ≤ 4^16 by positivity]))
  · have h := Nat.lt_pow_succ_log_self (by decide : 1 < 4) q
    have h' : (q:ℝ)+1 ≤ (4:ℝ)^(Nat.log 4 q + 1) := by exact_mod_cast h
    linarith [Nat.lt_floor_add_one x,show (4:ℝ)^(Nat.log 4 q+1)=4*(4:ℝ)^Nat.log 4 q by rw [pow_succ,mul_comm]]

/-- A logarithmic number of shells satisfies the occupancy requirement even
in the rarest cell. The bound holds simultaneously at every shell. -/
theorem logarithmic_shell_sizes (N l : ℕ) {p : ℝ} (hN : 0<N) (hp : 1≤p)
    (hL : (4:ℝ)^l*(8*p) ≤ Real.log N) :
    ∀ i : Fin (4^l), (8*l:ℝ) ≤ 128*N*shellMass p i.val := by
  intro i
  have npos : 0<(N:ℝ) := by exact_mod_cast hN
  have ppos : 0<p := by linarith
  have ij : (i.val:ℝ)+1 ≤ (4:ℝ)^l := by exact_mod_cast i.isLt
  have lL : (l:ℝ) ≤ (4:ℝ)^l := by
    clear hL i ij
    induction l with
    | zero => norm_num
    | succ k ih =>
      rw [Nat.cast_succ,pow_succ]
      linarith [one_le_pow₀ (by norm_num : (1:ℝ)≤4) (n := k)]
  have rad : 0<((2:ℝ)^(i.val+1))^p := by positivity
  have s : 0<Real.sqrt (N:ℝ) := Real.sqrt_pos.mpr npos
  have logtwo : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have cell : (((2:ℝ)^(i.val+1))^p)^2 ≤ Real.sqrt N := by
    apply (Real.log_le_log_iff (by positivity) s).mp
    rw [Real.log_pow,Real.log_rpow (by positivity),Real.log_pow,Real.log_sqrt npos.le]
    push_cast
    have e := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left logtwo (show 0≤(i.val:ℝ)+1 by positivity)) ppos.le
    have j := mul_le_mul_of_nonneg_left ij ppos.le
    nlinarith [mul_nonneg ((show 0≤(4:ℝ)^l by positivity)) ppos.le]
  have shell : Real.sqrt N ≤ (N:ℝ)*shellMass p i.val := by
    unfold shellMass
    rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (sq_pos_of_pos rad)]
    exact (mul_le_mul_of_nonneg_left cell s.le).trans_eq (by rw [← sq,Real.sq_sqrt npos.le])
  have logs := Real.log_le_sub_one_of_pos s
  rw [Real.log_sqrt npos.le] at logs
  have L := mul_le_mul_of_nonneg_left hp (show 0≤(4:ℝ)^l by positivity)
  linarith only [show (4:ℝ)^l*(8*p)=8*((4:ℝ)^l*p) by ring,hL,logs,L,lL,shell,s.le,
    show 128*(N:ℝ)*shellMass p i.val=128*((N:ℝ)*shellMass p i.val) by ring]
end TranAtomicAxis

namespace TranAtomicAxis
open OMA.S_arxiv_2610_12740
open scoped ENNReal

private theorem block_rate_algebra {b N L k p : ℝ} (hN : 0<N) (hL : 0<L) (hk : 0<k) :
    3*(b/((2:ℝ)^p*Real.sqrt L)*Real.sqrt (8*k/(2*N))/16)*L/(100*(8*k)) =
      (3/(6400*(2:ℝ)^p))*b*Real.sqrt (L/(N*k)) := by
  have hroot : Real.sqrt (8*k/(2*N))=2*Real.sqrt k/Real.sqrt N := by
    rw [show 8*k/(2*N) = 4*k/N by ring,Real.sqrt_div (by positivity),Real.sqrt_mul (by norm_num)]
    norm_num
  rw [hroot,Real.sqrt_div hL.le,Real.sqrt_mul hN.le]
  have sL := Real.sqrt_pos.mpr hL
  have sN := Real.sqrt_pos.mpr hN
  have sk := Real.sqrt_pos.mpr hk
  have sp : 0<(2:ℝ)^p := by positivity
  field_simp
  ring_nf
  simp [Real.sq_sqrt hL.le,Real.sq_sqrt hk.le]
  ring

/-- The lower half of Tran's conjecture, with the sample threshold and
comparison constant depending only on p. -/
theorem critical_minimax_lower (p : ℝ) (hp : 1≤p) :
    ∃ c : ℝ, 0<c ∧ ∃ N₀ : ℕ, ∀ d n m : ℕ, 0<d → 3 ≤ min n m → N₀ ≤ min n m →
      ∀ b : ℝ, 0<b → ENNReal.ofReal (c*b*rate (min n m)) ≤ minimaxRisk d n m p b := by
  let D := 8*p
  have hD : 1 ≤ D := by dsimp [D]; linarith
  have D0 : 0<D := by linarith
  let a := 3/(6400*(2:ℝ)^p)
  have a0 : 0<a := by dsimp [a]; positivity
  have log4 := Real.log_pos (by norm_num : (1:ℝ)<4)
  refine ⟨a*Real.sqrt (Real.log 4/(4*D)),by positivity,⌈Real.exp (D*(4:ℝ)^16)⌉₊,?_⟩
  intro d n m hd hn hlarge b hb
  let N := min n m
  have N0 : 0<N := by dsimp [N]; omega
  have n0 : 0<(N:ℝ) := by exact_mod_cast N0
  have exponential : Real.exp (D*(4:ℝ)^16) ≤ (N:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hlarge)
  have huge : D*(4:ℝ)^16 ≤ Real.log N := by simpa using Real.log_le_log (Real.exp_pos _) exponential
  have ln : 1 < Real.log N := by norm_num at huge; linarith
  obtain ⟨l,hl,hL,hU⟩ := select_shell_count (x := Real.log N/D) ((le_div_iff₀ D0).mpr (by linarith))
  let L := (4:ℝ)^l
  have L0 : 0<L := by dsimp [L]; positivity
  have l0 : 0<(l:ℝ) := by exact_mod_cast (show 0<l by omega)
  have Lmax : L*D ≤ Real.log N := (le_div_iff₀ D0).mp hL
  have Lmin : Real.log N ≤ 4*L*D := (div_le_iff₀ D0).mp hU
  have logmax : (l:ℝ)*Real.log 4 ≤ Real.log (Real.log N) := by
    rw [← Real.log_pow]
    apply Real.log_le_log L0
    exact (le_mul_of_one_le_right L0.le hD).trans Lmax
  have loglog := Real.log_pos ln
  have scalar : (Real.log 4/(4*D))*(Real.log N/((N:ℝ)*Real.log (Real.log N))) ≤ L/((N:ℝ)*l) := by
    have q := mul_le_mul_of_nonneg_right Lmin (mul_nonneg l0.le log4.le)
    have t := mul_le_mul_of_nonneg_left logmax (show 0 ≤ 4*L*D by positivity)
    field_simp
    nlinarith only [q.trans t]
  let v : Direction d := ⟨EuclideanSpace.single (⟨0,hd⟩ : Fin d) (1:ℝ),by simp⟩
  have one (M : ℕ) : ENNReal.ofReal ((a*Real.sqrt (Real.log 4/(4*D)))*b*rate N) ≤ minimaxRisk d N M p b := by
    apply le_trans _ (dimension_free_block_lower N M l N0 hl p b hp hb v (logarithmic_shell_sizes N l N0 hp Lmax))
    apply ENNReal.ofReal_le_ofReal
    rw [block_rate_algebra n0 L0 l0]
    unfold rate
    calc
      _ = (a*b)*Real.sqrt ((Real.log 4/(4*D))*(Real.log N/((N:ℝ)*Real.log (Real.log N)))) := by
        rw [Real.sqrt_mul (by positivity)]; ring
      _ ≤ (a*b)*Real.sqrt (L/((N:ℝ)*l)) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt scalar) (by positivity)
  rcases le_total n m with h | h
  · simpa only [N,min_eq_left h] using one m
  · rw [minimaxRisk_swap d n m]
    simpa only [N,min_eq_right h] using one n

end TranAtomicAxis

namespace CriticalSliced.PoissonBlock
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- The count estimator for a positive difference of probabilities. The
gate removes all contributions past the outer sample maximum. -/
noncomputable def positivePartEstimate (k K η : ℝ) (A B : ℕ) : ℝ :=
  let T := k*Real.sqrt (η*K/((A:ℝ)+B+K))
  let Z := fun t : ℝ => (1+Complex.I*((t/k:ℝ):ℂ))^A*(1-Complex.I*((t/k:ℝ):ℂ))^B
  let G := ((B:ℝ)-A)/(2*k)+(∫ t in (0:ℝ)..T, (1-(Z t).re)/t^2)/Real.pi
  if B=0 then 0 else max 0 (min 1 (3-(A:ℝ)/((B:ℝ)+K)))*G

theorem positivePartEstimate_zero {k K η : ℝ} (hK : 0<K) {A B : ℕ}
    (h : B=0 ∨ 3*((B:ℝ)+K) ≤ A) : positivePartEstimate k K η A B=0 := by
  rcases h with rfl | outside
  · simp [positivePartEstimate]
  by_cases z : B=0
  · simp [positivePartEstimate,z]
  have den : 0<(B:ℝ)+K := by positivity
  have hdiv : 3 ≤ (A:ℝ)/((B:ℝ)+K) := (le_div_iff₀ den).mpr outside
  have cap : min 1 (3-(A:ℝ)/((B:ℝ)+K)) ≤ 0 := (min_le_right _ _).trans (by linarith)
  simp [positivePartEstimate,z,max_eq_left cap]

/-- An inner-sample add-one difference can be nonzero only at thresholds
with a positive outer count and inner count smaller than the taper limit. -/
theorem positivePartEstimate_inner_support {k K η : ℝ} (hK : 0<K) {A B : ℕ}
    (hne : positivePartEstimate k K η (A+1) B - positivePartEstimate k K η A B ≠ 0) :
    0<B ∧ (A:ℝ)<3*((B:ℝ)+K) := by
  by_contra! bad
  have outside : B=0 ∨ 3*((B:ℝ)+K) ≤ A := by
    by_cases h : B=0
    · exact Or.inl h
    · exact Or.inr (bad (Nat.pos_of_ne_zero h))
  have succOutside : B=0 ∨ 3*((B:ℝ)+K) ≤ (A+1:ℕ) := outside.imp_right (fun z => by push_cast; linarith)
  exact hne (by rw [positivePartEstimate_zero hK succOutside,positivePartEstimate_zero hK outside,sub_self])

end CriticalSliced.PoissonBlock

namespace CriticalSliced.PoissonBlock
open MeasureTheory

private theorem cutoff_binomial_remainder (c : ℂ) (n : ℕ) :
    ∃ R : ℝ → ℂ, Continuous R ∧ ∀ t : ℝ,
      (1+c*(t:ℂ))^n=1+n*c*t+(t:ℂ)^2*R t := by
  induction n with
  | zero => exact ⟨fun _ => 0,continuous_const,by simp⟩
  | succ n ih =>
    obtain ⟨R,hR,eq⟩ := ih
    refine ⟨fun t => (n:ℂ)*c^2+R t*(1+c*t),by fun_prop,?_⟩
    intro t
    rw [pow_succ,eq,Nat.cast_succ]
    ring

/-- The real Fourier numerator vanishes to second order at zero for every
pair of observed counts. This supplies integrability at the lower endpoint
of the interval used in the positive-part estimator. -/
theorem positivePart_integrand_integrable (A B : ℕ) {k : ℝ} (hk : k≠0) (u v : ℝ) :
    IntervalIntegrable (fun t : ℝ =>
      (1-((1+Complex.I*((t/k:ℝ):ℂ))^A*(1-Complex.I*((t/k:ℝ):ℂ))^B).re)/t^2) volume u v := by
  obtain ⟨F,hF,eF⟩ := cutoff_binomial_remainder Complex.I A
  obtain ⟨G,hG,eG⟩ := cutoff_binomial_remainder (-Complex.I) B
  let R := fun t : ℝ => F t+G t+
    ((A:ℂ)*Complex.I+t*F t)*((B:ℂ)*(-Complex.I)+t*G t)
  have hR : Continuous R := by dsimp [R]; fun_prop
  have expansion (x : ℝ) : (1+Complex.I*(x:ℂ))^A*(1-Complex.I*(x:ℂ))^B =
      1+((A:ℂ)-(B:ℂ))*Complex.I*x+(x:ℂ)^2*R x := by
    rw [show 1-Complex.I*(x:ℂ)=1+(-Complex.I)*x by ring,eF,eG]
    dsimp [R]; ring
  have smooth : Continuous (fun t : ℝ => -(R (t/k)).re/k^2) := by fun_prop
  apply (intervalIntegrable_congr_ae (g := fun t : ℝ => -(R (t/k)).re/k^2) _).mpr (smooth.intervalIntegrable u v)
  filter_upwards [(volume.restrict (Set.uIoc u v)).ae_ne (0:ℝ)] with t ht
  rw [expansion]
  have hre : ((((A:ℂ)-(B:ℂ))*Complex.I)*((t/k:ℝ):ℂ)).re=0 := by simp [Complex.mul_re]
  have quad : ((((t/k:ℝ):ℂ)^2)*R (t/k)).re=(t/k)^2*(R (t/k)).re := by
    rw [← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  simp only [Complex.add_re,Complex.one_re,hre,quad,add_zero]
  field_simp
  <;> ring

end CriticalSliced.PoissonBlock

namespace CriticalSliced.PoissonBlock
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- Expected error envelope when replacing the deterministic reciprocal
Fourier cutoff by the observed one. The estimate is uniform in the total
Poisson intensity, including intensity zero. -/
theorem poisson_weighted_cutoff (s : ℝ≥0) {η K : ℝ} (hη : 0≤η) (hη1 : η≤1) (hK : 0<K) :
    (∫⁻ n : ℕ, ENNReal.ofReal ((1+Real.exp (η*K/2)+Real.exp ((n:ℝ)*(η*K/((s:ℝ)+K))/2))*
      |Real.sqrt ((n:ℝ)+K)-Real.sqrt ((s:ℝ)+K)|) ∂poissonMeasure s) ≤
      ENNReal.ofReal (10*Real.exp (2*η*K)) := by
  let P := poissonMeasure s
  let a := η*K/((s:ℝ)+K)
  let g := fun n : ℕ => Real.exp ((n:ℝ)*a)
  let w := fun n : ℕ => Real.sqrt ((n:ℝ)+K)-Real.sqrt ((s:ℝ)+K)
  let E := Real.exp (2*η*K)
  have E1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have small : Real.exp (η*K) ≤ E := Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hη hK.le])
  have ig : Integrable g P := by
    apply Integrable.of_integral_ne_zero
    change (∫ n : ℕ, Real.exp ((n:ℝ)*a) ∂poissonMeasure s) ≠ 0
    simp_rw [Real.exp_nat_mul]
    rw [integral_power]
    exact (Real.exp_pos _).ne'
  have upperG : (∫⁻ n : ℕ, ENNReal.ofReal (g n) ∂P) ≤ ENNReal.ofReal E := by
    rw [← ofReal_integral_eq_lintegral_ofReal ig (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))]
    exact ENNReal.ofReal_le_ofReal (poisson_cutoff_envelope s hη hη1 hK)
  have upperW : (∫⁻ n : ℕ, ENNReal.ofReal ((w n)^2) ∂P) ≤ 1 := by
    apply (poisson_sqrt_cutoff s hK).trans
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ (by positivity)]
    linarith
  have pt (n : ℕ) :
      (1+Real.exp (η*K/2)+Real.exp ((n:ℝ)*a/2))*|w n| ≤
      6*E+3*g n+(w n)^2 := by
    let X := Real.exp (η*K/2)
    let Y := Real.exp ((n:ℝ)*a/2)
    have hx : X^2 ≤ E := by
      dsimp [X]; rw [sq,← Real.exp_add]; convert! small using 2 <;> ring
    have hy : Y^2=g n := by dsimp [Y,g]; rw [sq,← Real.exp_add]; congr 1; ring
    change (1+X+Y)*|w n| ≤ _
    nlinarith [sq_nonneg (1+X+Y-|w n|),sq_nonneg (1-X),sq_nonneg (1-Y),sq_nonneg (X-Y),
      sq_abs (w n),sq_nonneg (w n), (Real.exp_pos ((n:ℝ)*a)).le]
  calc
    _ ≤ ∫⁻ n : ℕ, ENNReal.ofReal (6*E)+ENNReal.ofReal 3*ENNReal.ofReal (g n)+ENNReal.ofReal ((w n)^2) ∂P := by
      apply lintegral_mono
      intro n
      simpa [ENNReal.ofReal_add (show 0≤6*E+3*g n by have := (Real.exp_pos ((n:ℝ)*a)).le; dsimp [g,E]; positivity) (sq_nonneg _),
        ENNReal.ofReal_add (show 0≤6*E by positivity) (show 0≤3*g n by dsimp [g]; positivity),
        ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3)] using ENNReal.ofReal_le_ofReal (pt n)
    _ ≤ ENNReal.ofReal (6*E)+ENNReal.ofReal 3*ENNReal.ofReal E+1 := by
      rw [lintegral_add_left (measurable_of_countable _),lintegral_add_left measurable_const,
        lintegral_const_mul _ (measurable_of_countable _)]
      simp only [lintegral_const,measure_univ,mul_one]
      gcongr
    _ ≤ _ := by
      rw [← ENNReal.ofReal_one,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3),
        ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by change 6*E+3*E+1≤10*E; linarith)

end CriticalSliced.PoissonBlock

namespace CriticalSliced.PoissonBlock
open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- A deterministic Fourier envelope valid at every frequency and count,
obtained before taking any Poisson expectation. -/
theorem count_frequency_envelope (A B : ℕ) (x : ℝ) :
    |1-((1+Complex.I*(x:ℂ))^A*(1-Complex.I*(x:ℂ))^B).re| ≤
      1+Real.exp (((A:ℝ)+B)*x^2/2) := by
  let Z := (1+Complex.I*(x:ℂ))^A*(1-Complex.I*(x:ℂ))^B
  have hp : Complex.normSq (1+Complex.I*(x:ℂ))=1+x^2 := by simp [Complex.normSq_apply,pow_two]
  have hm : Complex.normSq (1-Complex.I*(x:ℂ))=1+x^2 := by simp [Complex.normSq_apply,pow_two]
  have exactSq : ‖Z‖^2=(1+x^2)^(A+B) := by
    rw [Complex.sq_norm]; simp [Z,hp,hm,pow_add]
  have base : 1+x^2≤Real.exp (x^2) := by linarith [Real.add_one_le_exp (x^2)]
  have power := pow_le_pow_left₀ (by positivity : 0≤1+x^2) base (A+B)
  have eq : (Real.exp (x^2))^(A+B)=(Real.exp (((A:ℝ)+B)*x^2/2))^2 := by
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul]; push_cast; congr 1; ring
  rw [← exactSq,eq] at power
  have hn : ‖Z‖ ≤ Real.exp (((A:ℝ)+B)*x^2/2) := by nlinarith [Real.exp_pos (((A:ℝ)+B)*x^2/2),norm_nonneg Z]
  calc
    |1-Z.re| ≤ |(1:ℝ)|+|Z.re| := abs_sub _ _
    _ ≤ _ := by rw [abs_one]; exact add_le_add le_rfl ((Complex.abs_re_le_norm Z).trans hn)

/-- For fixed frequency, the expectation of the real integrand is the
cosine integrand in the absolute-value formula. -/
theorem mean_fourier_integrand (r s : ℝ≥0) (t k : ℝ) :
    (∫ z : ℕ×ℕ, (1-((1+Complex.I*((t/k:ℝ):ℂ))^z.1*(1-Complex.I*((t/k:ℝ):ℂ))^z.2).re)/t^2
      ∂(poissonMeasure r).prod (poissonMeasure s)) =
      (1-Real.cos ((t/k)*((r:ℝ)-s)))/t^2 := by
  let P := (poissonMeasure r).prod (poissonMeasure s)
  let Z := fun z : ℕ×ℕ => (1+Complex.I*((t/k:ℝ):ℂ))^z.1*(1-Complex.I*((t/k:ℝ):ℂ))^z.2
  have hz := fourier_unbiased r s (t/k)
  have hi : Integrable Z P := Integrable.of_integral_ne_zero (hz.trans_ne (Complex.exp_ne_zero _))
  change (∫ z, (1-(Z z).re)/t^2 ∂P)=_
  have hRe : Integrable (fun z => (Z z).re) P := hi.re
  rw [integral_div,integral_sub (integrable_const (1:ℝ)) hRe,integral_const,probReal_univ,one_smul]
  have ere : (∫ z, (Z z).re ∂P)=(∫ z, Z z ∂P).re := integral_re hi
  rw [ere,show (∫ z, Z z ∂P)=_ from hz]
  congr 2
  rw [Complex.exp_re]
  simp [Complex.mul_re,Complex.mul_im]
end CriticalSliced.PoissonBlock

namespace CriticalSliced.PoissonBlock
open MeasureTheory Set
open scoped ENNReal

private theorem laplace_cos_sub (u : ℝ) (hu : 0<u) :
    (∫ t : ℝ in Ioi 0, u*Real.exp (-u*t)*(1-Real.cos t))=(1+u^2)⁻¹ := by
  let z := -(u:ℂ)+Complex.I
  have hr : z.re<0 := by simpa [z] using hu
  have integ := integrableOn_exp_mul_complex_Ioi hr 0
  have hrfun (t : ℝ) : (Complex.exp (z*t)).re=Real.exp (-u*t)*Real.cos t := by
    simp [Complex.exp_re,z,Complex.mul_re,Complex.mul_im]
  have ev : (∫ t : ℝ in Ioi 0, (Complex.exp (z*t)).re)=u/(1+u^2) := by
    rw [show (∫ t : ℝ in Ioi 0, (Complex.exp (z*t)).re) = (∫ t : ℝ in Ioi 0, Complex.exp (z*t)).re from integral_re integ,
      integral_exp_mul_complex_Ioi hr]
    simp [z,Complex.div_re,Complex.normSq_apply,pow_two,add_comm]
  have hrInt : IntegrableOn (fun t : ℝ => (Complex.exp (z*t)).re) (Ioi 0) := integ.re
  have h1 := integrableOn_exp_mul_Ioi (a := -u) (by linarith) 0
  calc
    _ = u*((∫ t : ℝ in Ioi 0, Real.exp (-u*t))-(∫ t : ℝ in Ioi 0, (Complex.exp (z*t)).re)) := by
      rw [← integral_sub h1 hrInt,← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x _; dsimp only; rw [hrfun]; ring
    _ = _ := by
      rw [integral_exp_mul_Ioi (a := -u) (by linarith),ev]
      simp only [mul_zero,Real.exp_zero,neg_div_neg_eq]
      have h : 0<1+u^2 := by positivity
      field_simp; ring

/-- The cosine normalization in the positive-part estimator, proved by a
nonnegative Laplace representation and Tonelli on the two positive axes. -/
theorem integral_cosine_kernel :
    (∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal ((1-Real.cos t)/t^2))=ENNReal.ofReal (Real.pi/2) := by
  let f := fun t u : ℝ => ENNReal.ofReal (u*Real.exp (-u*t)*(1-Real.cos t))
  have row (t : ℝ) (ht : 0<t) : (∫⁻ u : ℝ in Ioi 0, f t u) = ENNReal.ofReal ((1-Real.cos t)/t^2) := by
    have ev : (∫ u : ℝ in Ioi 0, u*Real.exp (-u*t))=(1/t)^2 := by
      convert! Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=2) (by norm_num) ht using 1
      · congr 1; funext u
        norm_num [neg_mul,mul_comm]
      · norm_num [Real.Gamma_nat_eq_factorial]
    have ig : IntegrableOn (fun u : ℝ => u*Real.exp (-u*t)) (Ioi 0) :=
      Integrable.of_integral_ne_zero (ev.trans_ne (by positivity))
    have co : 0 ≤ 1-Real.cos t := sub_nonneg.mpr (Real.cos_le_one _)
    dsimp [f]
    rw [← ofReal_integral_eq_lintegral_ofReal (ig.mul_const _) (by
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi 0) measurableSet_Ioi] with u hu
      exact mul_nonneg (mul_nonneg (le_of_lt hu) (Real.exp_pos _).le) co),
      integral_mul_const,ev]
    congr 1; ring
  have col (u : ℝ) (hu : 0<u) : (∫⁻ t : ℝ in Ioi 0, f t u)=ENNReal.ofReal ((1+u^2)⁻¹) := by
    have ev := laplace_cos_sub u hu
    have ig := Integrable.of_integral_ne_zero (ev.trans_ne (by positivity))
    dsimp [f]
    rw [← ofReal_integral_eq_lintegral_ofReal ig (Filter.Eventually.of_forall
      (fun t => mul_nonneg (mul_nonneg hu.le (Real.exp_pos _).le) (sub_nonneg.mpr (Real.cos_le_one _)))),ev]
  calc
    _ = ∫⁻ t : ℝ in Ioi 0, ∫⁻ u : ℝ in Ioi 0, f t u := lintegral_congr_ae (by
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi 0) measurableSet_Ioi] with t ht using (row t ht).symm)
    _ = ∫⁻ u : ℝ in Ioi 0, ∫⁻ t : ℝ in Ioi 0, f t u := lintegral_lintegral_swap (by dsimp [f,Function.uncurry]; fun_prop)
    _ = ∫⁻ u : ℝ in Ioi 0, ENNReal.ofReal ((1+u^2)⁻¹) := lintegral_congr_ae (by
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi 0) measurableSet_Ioi] with u hu using col u hu)
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal integrable_inv_one_add_sq.integrableOn (Filter.Eventually.of_forall (fun x => by positivity))]
      simp
end CriticalSliced.PoissonBlock

namespace CriticalSliced.PoissonBlock
open MeasureTheory Set
open scoped ENNReal

theorem scaled_cosine_integral (x : ℝ) :
    (∫ t : ℝ in Ioi 0, (1-Real.cos (x*t))/t^2) = Real.pi/2*|x| := by
  let g := fun t : ℝ => (1-Real.cos t)/t^2
  have unit : (∫ t in Ioi 0, g t)=Real.pi/2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun t => div_nonneg (sub_nonneg.mpr (Real.cos_le_one t)) (sq_nonneg _))) ((by fun_prop : Measurable (fun t : ℝ => (1-Real.cos t)/t^2)).aestronglyMeasurable)]
    rw [integral_cosine_kernel,ENNReal.toReal_ofReal (by positivity)]
  by_cases hx : x=0
  · simp [hx]
  have hp := abs_pos.mpr hx
  have cosEq (t : ℝ) : Real.cos (|x| *t)=Real.cos (x*t) := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,neg_mul,Real.cos_neg]
  calc
    _ = ∫ t : ℝ in Ioi 0, |x|^2*g (|x| *t) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp [g]; rw [cosEq,mul_pow]; field_simp
    _ = _ := by rw [integral_const_mul,integral_comp_mul_left_Ioi g 0 hp,mul_zero,unit,smul_eq_mul]; field_simp <;> ring

/-- Deterministic-cutoff bias for the cosine representation, uniformly
over both rates. This is the bias before the observed-count cutoff and taper. -/
theorem truncated_positive_part_bias (a c : ℝ) {T : ℝ} (hT : 0<T) :
    |(c-a)/2 + (∫ t in (0:ℝ)..T, (1-Real.cos ((a-c)*t))/t^2)/Real.pi - max (c-a) 0| ≤
      2/(Real.pi*T) := by
  let f := fun t : ℝ => (1-Real.cos ((a-c)*t))/t^2
  have f0 t : 0≤f t := div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg _)
  have ev : (∫ t : ℝ in Ioi 0, f t)=Real.pi/2*|a-c| := scaled_cosine_integral (a-c)
  have ig : IntegrableOn f (Ioi 0) := by
    by_cases h : a=c
    · subst c; simp [f]
    exact Integrable.of_integral_ne_zero (ev.trans_ne (mul_ne_zero (by positivity) (abs_ne_zero.mpr (sub_ne_zero.mpr h))))
  have it := ig.mono_set (Ioi_subset_Ioi hT.le)
  have sum := intervalIntegral.integral_interval_add_Ioi ig it
  have tail0 : 0 ≤ ∫ t in Ioi T, f t := integral_nonneg (fun t => f0 t)
  have pw (t : ℝ) (ht : T<t) : t^(-2:ℝ)=1/t^2 := by
    rw [Real.rpow_neg (hT.trans ht).le,Real.rpow_two,one_div]
  have model := integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hT
  have ub : (∫ t in Ioi T, f t) ≤ 2/T := by
    calc
      _ ≤ ∫ t : ℝ in Ioi T, 2*t^(-2:ℝ) := by
        apply integral_mono_ae it (model.const_mul 2)
        filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi T) measurableSet_Ioi] with t ht
        rw [pw t ht]; dsimp [f]
        rw [mul_one_div]
        gcongr
        linarith [Real.neg_one_le_cos ((a-c)*t)]
      _ = _ := by
        rw [integral_const_mul,integral_Ioi_rpow_of_lt (a := -2) (by norm_num) hT]
        norm_num [Real.rpow_neg_one]; ring
  have pos := Real.pi_pos
  have eqmax : max (c-a) 0=((c-a)+|a-c|)/2 := by
    rcases le_total a c with h | h
    · rw [max_eq_left (sub_nonneg.mpr h),abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_right (sub_nonpos.mpr h),abs_of_nonneg (sub_nonneg.mpr h)]; ring
  change |(c-a)/2+(∫ t in (0:ℝ)..T, f t)/Real.pi-max (c-a) 0|≤_
  rw [eqmax,show (c-a)/2+(∫ t in (0:ℝ)..T, f t)/Real.pi-((c-a)+|a-c|)/2 =
    -(∫ t in Ioi T, f t)/Real.pi by field_simp; linarith [sum.trans ev]]
  rw [abs_div,abs_neg,abs_of_nonneg tail0,abs_of_pos pos]
  calc
    _ ≤ (2/T)/Real.pi := by gcongr
    _ = _ := by ring
end CriticalSliced.PoissonBlock

namespace CriticalSliced.PoissonBlock
open MeasureTheory Set

/-- Integrating a bounded Fourier numerator between two positive cutoffs
costs their reciprocal difference, with no ordering hypothesis. -/
theorem change_fourier_cutoff {a b C : ℝ} (ha : 0<a) (hb : 0<b) (hC : 0≤C)
    (f : ℝ → ℝ) (bound : ∀ t ∈ uIcc a b, |f t| ≤ C) :
    |∫ t in a..b, f t/t^2| ≤ C*|a⁻¹-b⁻¹| := by
  have low : 0 < min a b := lt_min ha hb
  have nz : (0:ℝ) ∉ uIcc a b := fun h => (not_le_of_gt low) h.1
  have ig : IntervalIntegrable (fun t : ℝ => C*t^(-2:ℤ)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.mul
    exact continuousOn_id.zpow₀ (-2) (fun t ht => Or.inl (ne_of_gt (low.trans_le ht.1)))
  have major : ∀ᵐ t ∂volume.restrict (uIoc a b), ‖f t/t^2‖ ≤ C*t^(-2:ℤ) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=uIoc a b) measurableSet_uIoc] with t ht
    have h := bound t ⟨ht.1.le, ht.2⟩
    have tn := low.trans ht.1
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg t),div_eq_mul_inv]
    simpa using mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (sq_nonneg t))
  have ev : (∫ t : ℝ in a..b, C*t^(-2:ℤ))=C*(a⁻¹-b⁻¹) := by
    rw [intervalIntegral.integral_const_mul,integral_zpow (n:=(-2:ℤ)) (Or.inr ⟨by decide,nz⟩)]
    norm_num <;> ring_nf <;> simp
  have h := intervalIntegral.norm_integral_le_abs_of_norm_le major ig
  rwa [Real.norm_eq_abs,ev,abs_mul,abs_of_nonneg hC] at h

end CriticalSliced.PoissonBlock

namespace CriticalSliced.PoissonBlock
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- Absolute difference between the integrals at the observed and expected
cutoffs, averaged under the two original independent Poisson count laws. -/
theorem observed_cutoff_error (r s : ℝ≥0) {k K η : ℝ} (hk : 0<k) (hK : 0<K)
    (hη : 0<η) (hη1 : η≤1) :
    let S := (r:ℝ)+s
    let T := fun u : ℝ => k*Real.sqrt (η*K/(u+K))
    (∫⁻ z : ℕ×ℕ, ENNReal.ofReal
      |∫ t in T S..T ((z.1:ℝ)+z.2),
        (1-((1+Complex.I*((t/k:ℝ):ℂ))^z.1*(1-Complex.I*((t/k:ℝ):ℂ))^z.2).re)/t^2|
      ∂(poissonMeasure r).prod (poissonMeasure s)) ≤
      ENNReal.ofReal (10*Real.exp (2*η*K)/(k*Real.sqrt (η*K))) := by
  intro S T
  let h := η*K
  let pref := k*Real.sqrt h
  have h0 : 0<h := mul_pos hη hK
  have pf : 0<pref := by dsimp [pref]; positivity
  have S0 : 0≤S := by dsimp [S]; positivity
  have cut (u : ℝ) (hu : 0≤u) : T u = pref/Real.sqrt (u+K) := by
    dsimp [T,pref,h]; rw [Real.sqrt_div (by positivity)]; ring
  have cutpos (u : ℝ) (hu : 0≤u) : 0<T u := by rw [cut u hu]; positivity
  have cut_sq (x u : ℝ) (hu : 0≤u) (x0 : 0≤x) (cap : x≤T u) :
      (x/k)^2 ≤ h/(u+K) := by
    have small : x/k ≤ Real.sqrt (h/(u+K)) := (div_le_iff₀ hk).mpr (by simpa [T,h,mul_comm] using cap)
    exact (pow_le_pow_left₀ (div_nonneg x0 hk.le) small 2).trans_eq (Real.sq_sqrt (by positivity))
  let E := fun n : ℝ => 1+Real.exp (h/2)+Real.exp (n*(h/(S+K))/2)
  let W := fun n : ℕ => E n*|Real.sqrt ((n:ℝ)+K)-Real.sqrt (S+K)|
  have cap (A B : ℕ) :
      |∫ t in T S..T ((A:ℝ)+B), (1-((1+Complex.I*((t/k:ℝ):ℂ))^A*(1-Complex.I*((t/k:ℝ):ℂ))^B).re)/t^2|
        ≤ W (A+B)/pref := by
    let n := (A:ℝ)+B
    have n0 : 0≤n := by dsimp [n]; positivity
    have bd (t : ℝ) (ht : t ∈ uIcc (T S) (T n)) :
        |1-((1+Complex.I*((t/k:ℝ):ℂ))^A*(1-Complex.I*((t/k:ℝ):ℂ))^B).re| ≤ E n := by
      apply (count_frequency_envelope A B (t/k)).trans
      have t0 : 0≤t := (le_min (cutpos S S0).le (cutpos n n0).le).trans ht.1
      rcases le_max_iff.mp ht.2 with hts | htn
      · have square := mul_le_mul_of_nonneg_left (cut_sq t S S0 t0 hts) n0
        have e := Real.exp_le_exp.mpr (show n*(t/k)^2/2≤n*(h/(S+K))/2 by linarith)
        change 1+Real.exp (n*(t/k)^2/2)≤1+Real.exp (h/2)+Real.exp (n*(h/(S+K))/2)
        linarith [Real.exp_pos (h/2)]
      · have square := mul_le_mul_of_nonneg_left (cut_sq t n n0 t0 htn) n0
        have prod : n*(h/(n+K))≤h := by
          rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
          nlinarith [mul_nonneg h0.le hK.le]
        have e := Real.exp_le_exp.mpr (show n*(t/k)^2/2≤h/2 by linarith)
        change 1+Real.exp (n*(t/k)^2/2)≤1+Real.exp (h/2)+Real.exp (n*(h/(S+K))/2)
        linarith [Real.exp_pos (n*(h/(S+K))/2)]
    apply (change_fourier_cutoff (cutpos S S0) (cutpos n n0) (show 0≤E n by dsimp [E]; positivity) _ bd).trans_eq
    rw [cut S S0,cut n n0,inv_div,inv_div,← sub_div,abs_div,abs_sub_comm,abs_of_pos pf]
    dsimp [W,n]; push_cast; ring
  let P := (poissonMeasure r).prod (poissonMeasure s)
  have law : P.map (fun z : ℕ×ℕ => z.1+z.2)=poissonMeasure (r+s) := poissonMeasure_conv_poissonMeasure r s
  have major : (∫⁻ z : ℕ×ℕ, ENNReal.ofReal (W (z.1+z.2)) ∂P) ≤ ENNReal.ofReal (10*Real.exp (2*η*K)) := by
    rw [← lintegral_map (f:=fun n => ENNReal.ofReal (W n)) (measurable_of_countable _) (by fun_prop),law]
    exact poisson_weighted_cutoff (r+s) hη.le hη1 hK
  calc
    _ ≤ ∫⁻ z : ℕ×ℕ, ENNReal.ofReal (W (z.1+z.2)/pref) ∂P := lintegral_mono (fun z => ENNReal.ofReal_le_ofReal (cap z.1 z.2))
    _ = (∫⁻ z : ℕ×ℕ, ENNReal.ofReal (W (z.1+z.2)) ∂P)*ENNReal.ofReal pref⁻¹ := by
      simp_rw [div_eq_inv_mul,ENNReal.ofReal_mul (inv_nonneg.mpr pf.le),mul_comm (ENNReal.ofReal pref⁻¹)]
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := by
      rw [div_eq_inv_mul,ENNReal.ofReal_mul (by positivity),mul_comm]
      exact mul_le_mul_of_nonneg_left major zero_le

end CriticalSliced.PoissonBlock

namespace CriticalSliced.PoissonBlock
open MeasureTheory ProbabilityTheory

/-- A uniform Taylor remainder for a product of linear factors. The
exponential dependence on degree has finite mean for Poisson counts. -/
private theorem product_linear_error (cs : List ℂ) (hc : ∀ c ∈ cs, ‖c‖ ≤ 1)
    (x R : ℝ) (hx : |x|≤R) :
    ‖(cs.map (fun c => 1+c*(x:ℂ))).prod-(1+cs.sum*(x:ℂ))‖ ≤ x^2*(2+R)^cs.length := by
  have R0 := (abs_nonneg x).trans hx
  have base : 1 ≤ 2+R := by linarith
  have sz (n : ℕ) : (n:ℝ) ≤ (2+R)^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ,pow_succ]
      nlinarith [one_le_pow₀ (n:=n) base,mul_nonneg R0 (pow_nonneg (by linarith : 0≤2+R) n)]
  induction cs with
  | nil => simp; positivity
  | cons c cs ih =>
    have c1 := hc c (by simp)
    have hcs (a) (ha : a∈cs) := hc a (by simp [ha])
    let P := (cs.map (fun a => 1+a*(x:ℂ))).prod
    let E := P-(1+cs.sum*(x:ℂ))
    have previous : ‖E‖ ≤ x^2*(2+R)^cs.length := ih hcs
    have sumBound (ls : List ℂ) (hs : ∀ c ∈ ls, ‖c‖ ≤ 1) : ‖ls.sum‖ ≤ ls.length := by
      induction ls with
      | nil => simp
      | cons v vs ih =>
        simp only [List.sum_cons,List.length_cons,Nat.cast_succ]
        apply (norm_add_le _ _).trans
        have start := hs v (by simp)
        have tail := ih (fun w hw => hs w (by simp [hw]))
        linarith
    have hsum := sumBound cs hcs
    have eq : (1+c*(x:ℂ))*P-(1+(c+cs.sum)*(x:ℂ)) =
        (1+c*(x:ℂ))*E+c*cs.sum*(x:ℂ)^2 := by dsimp [E]; ring
    simp only [List.map_cons,List.prod_cons,List.sum_cons,List.length_cons,pow_succ]
    change ‖(1+c*(x:ℂ))*P-(1+(c+cs.sum)*(x:ℂ))‖ ≤ _
    rw [eq]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    have f : ‖1+c*(x:ℂ)‖ ≤ 1+R := by
      apply (norm_add_le _ _).trans
      rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      nlinarith [mul_le_mul_of_nonneg_right c1 (abs_nonneg x)]
    have hprod := mul_le_mul f previous (norm_nonneg E) (by linarith)
    have hcoeff := mul_le_mul c1 hsum (norm_nonneg _) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hcoeff (sq_nonneg x),
      mul_le_mul_of_nonneg_right (sz cs.length) (sq_nonneg x)]

/-- Uniform integrable majorant at all frequencies up to a fixed cutoff,
including the removable singularity at zero. -/
theorem uniform_integrand_bound (A B : ℕ) {k T : ℝ} (hk : 0<k) (hT : 0≤T)
    (t : ℝ) (ht : |t|≤T) :
    |(1-((1+Complex.I*((t/k:ℝ):ℂ))^A*(1-Complex.I*((t/k:ℝ):ℂ))^B).re)/t^2| ≤
      (2+T/k)^(A+B)/k^2 := by
  let cs := List.replicate A Complex.I ++ List.replicate B (-Complex.I)
  have hc : ∀ c ∈ cs, ‖c‖ ≤ 1 := by
    intro c h
    rcases List.mem_append.mp h with h | h
    · have := List.eq_of_mem_replicate h; subst c; simp
    · have := List.eq_of_mem_replicate h; subst c; simp
  have eq := product_linear_error cs hc (t/k) (T/k) (by rw [abs_div,abs_of_pos hk]; gcongr)
  let Z := (1+Complex.I*((t/k:ℝ):ℂ))^A*(1-Complex.I*((t/k:ℝ):ℂ))^B
  have simple : ‖Z-(1+((A:ℂ)-(B:ℂ))*Complex.I*((t/k:ℝ):ℂ))‖ ≤ (t/k)^2*(2+T/k)^(A+B) := by
    simpa [cs,Z,List.sum_replicate,nsmul_eq_mul,sub_mul,sub_eq_add_neg,add_mul] using eq
  have r := (Complex.abs_re_le_norm _).trans simple
  have realEq : (Z-(1+((A:ℂ)-(B:ℂ))*Complex.I*((t/k:ℝ):ℂ))).re=Z.re-1 := by simp [Complex.mul_re]
  rw [realEq,abs_sub_comm] at r
  change |(1-Z.re)/t^2| ≤ _
  rw [abs_div,abs_of_nonneg (sq_nonneg t)]
  by_cases zero : t=0
  · subst t; simp; positivity
  · rw [div_le_iff₀ (sq_pos_of_ne_zero zero)]
    apply r.trans_eq; ring
end CriticalSliced.PoissonBlock

namespace CriticalSliced.PoissonBlock
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

/-- Nonasymptotic fixed-cutoff identity for the random count estimator.
The exchange of expectation and integration uses joint integrability down
to frequency zero under the actual product Poisson law. -/
theorem expected_fixed_cutoff (r s : ℝ≥0) {k T : ℝ} (hk : 0<k) (hT : 0≤T) :
    (∫ z : ℕ×ℕ, (∫ t in (0:ℝ)..T,
      (1-((1+Complex.I*((t/k:ℝ):ℂ))^z.1*(1-Complex.I*((t/k:ℝ):ℂ))^z.2).re)/t^2)
      ∂(poissonMeasure r).prod (poissonMeasure s)) =
      ∫ t in (0:ℝ)..T, (1-Real.cos ((t/k)*((r:ℝ)-s)))/t^2 := by
  let P := (poissonMeasure r).prod (poissonMeasure s)
  let V := volume.restrict (uIoc 0 T)
  letI : IsFiniteMeasure V := ⟨by dsimp [V]; simp [uIoc_of_le hT,Measure.restrict_apply]⟩
  let f := fun (t : ℝ) (z : ℕ×ℕ) => (1-((1+Complex.I*((t/k:ℝ):ℂ))^z.1*
    (1-Complex.I*((t/k:ℝ):ℂ))^z.2).re)/t^2
  let b := 2+T/k
  have pos : 0<b := by dsimp [b]; positivity
  have ig (q : ℝ≥0) : Integrable (fun n : ℕ => b^n) (poissonMeasure q) :=
    Integrable.of_integral_ne_zero ((integral_power q b).trans_ne (Real.exp_pos _).ne')
  have igP : Integrable (fun z : ℕ×ℕ => b^(z.1+z.2)/k^2) P := by
    simpa only [pow_add] using ((ig r).mul_prod (ig s)).div_const (k^2)
  have bound : Integrable (fun z : ℝ×(ℕ×ℕ) => b^(z.2.1+z.2.2)/k^2) (V.prod P) := by
    simpa using (integrable_const (μ:=V) (1:ℝ)).mul_prod igP
  have m : Measurable (Function.uncurry f) := by
    dsimp [Function.uncurry,f]
    fun_prop
  have joint : Integrable (Function.uncurry f) (V.prod P) := by
    apply bound.mono' m.aestronglyMeasurable
    have zmem : ∀ᵐ z ∂V.prod P, z.1 ∈ uIoc 0 T :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) measurableSet_uIoc)
    filter_upwards [zmem] with z hz
    rw [uIoc_of_le hT] at hz
    exact uniform_integrand_bound z.2.1 z.2.2 hk hT z.1 (by rw [abs_of_pos hz.1]; exact hz.2)
  calc
    _ = ∫ t in (0:ℝ)..T, ∫ z : ℕ×ℕ, f t z ∂P := (intervalIntegral_integral_swap joint).symm
    _ = _ := intervalIntegral.integral_congr (fun t _ => mean_fourier_integrand r s t k)
end CriticalSliced.PoissonBlock

namespace CriticalSliced.PoissonBlock
open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- Bias of the fixed-cutoff Poisson Fourier term after adding the mean
of the signed count term. This is uniform in both Poisson intensities. -/
theorem poisson_fixed_cutoff_bias (r s : ℝ≥0) {k T : ℝ} (hk : 0<k) (hT : 0<T) :
    |((s:ℝ)/k-(r:ℝ)/k)/2 +
      (∫ z : ℕ×ℕ, (∫ t in (0:ℝ)..T,
        (1-((1+Complex.I*((t/k:ℝ):ℂ))^z.1*(1-Complex.I*((t/k:ℝ):ℂ))^z.2).re)/t^2)
        ∂(poissonMeasure r).prod (poissonMeasure s))/Real.pi -
      max ((s:ℝ)/k-(r:ℝ)/k) 0| ≤ 2/(Real.pi*T) := by
  rw [expected_fixed_cutoff r s hk hT.le]
  have h (t : ℝ) : (t/k)*((r:ℝ)-s)=((r:ℝ)/k-(s:ℝ)/k)*t := by ring
  simp_rw [h]
  exact truncated_positive_part_bias ((r:ℝ)/k) ((s:ℝ)/k) hT

end CriticalSliced.PoissonBlock

namespace CriticalSliced.PoissonBlock
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- In the large inner-intensity regime the gate is exponentially rare even
after weighting by the outer count plus the smoothing parameter. -/
theorem rare_gate_weight (r s : ℝ≥0) {K : ℝ} (hK : 0≤K)
    (sep : 16*((s:ℝ)+K) ≤ r) :
    (∫⁻ z : ℕ×ℕ, ENNReal.ofReal (if (z.1:ℝ)<3*((z.2:ℝ)+K) then (z.2:ℝ)+K else 0)
      ∂(poissonMeasure r).prod (poissonMeasure s)) ≤ ENNReal.ofReal (4*Real.exp (-(r:ℝ)/16)) := by
  let p := Real.exp (-(1:ℝ)/4)
  let q := Real.exp 1
  have p0 : 0<p := Real.exp_pos _
  have q0 : 0<q := Real.exp_pos _
  have psmall : p≤4/5 := by
    dsimp [p]
    rw [show -(1:ℝ)/4=-(1/4:ℝ) by ring,Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp ((1:ℝ)/4)]
  have qsmall : q≤3 := Real.exp_one_lt_three.le
  let P := (poissonMeasure r).prod (poissonMeasure s)
  let g := fun z : ℕ×ℕ => p^z.1*q^z.2
  have ig : Integrable g P :=
    (Integrable.of_integral_ne_zero ((integral_power r p).trans_ne (Real.exp_pos _).ne')).mul_prod
    (Integrable.of_integral_ne_zero ((integral_power s q).trans_ne (Real.exp_pos _).ne'))
  have tilt : (∫ z, g z ∂P)=Real.exp ((r:ℝ)*(p-1)+(s:ℝ)*(q-1)) := by
    dsimp [P,g]; rw [integral_prod_mul,integral_power,integral_power,Real.exp_add]
  have pt (z : ℕ×ℕ) :
      (if (z.1:ℝ)<3*((z.2:ℝ)+K) then (z.2:ℝ)+K else 0) ≤ (4*Real.exp K)*g z := by
    split_ifs with gate
    · have ex := Real.exp_le_exp.mpr (show ((z.2:ℝ)+K)/4 ≤ K+(z.1:ℝ)*(-1/4)+(z.2:ℝ)*1 by linarith)
      have lower := Real.add_one_le_exp (((z.2:ℝ)+K)/4)
      dsimp [g,p,q]
      rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add, mul_assoc,← Real.exp_add]
      rw [add_assoc] at ex
      linarith only [lower,ex]
    · dsimp [g]; positivity
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal ((4*Real.exp K)*g z) ∂P := lintegral_mono (fun z => ENNReal.ofReal_le_ofReal (pt z))
    _ = ENNReal.ofReal (4*Real.exp (K+((r:ℝ)*(p-1)+(s:ℝ)*(q-1)))) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (ig.const_mul _) (Filter.Eventually.of_forall (fun z => by dsimp [g]; positivity)),
        integral_const_mul,tilt]
      simp only [Real.exp_add,mul_assoc]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left psmall r.property,mul_le_mul_of_nonneg_left qsmall s.property,r.property,s.property]
end CriticalSliced.PoissonBlock

namespace CriticalSliced.PoissonBlock
open MeasureTheory ProbabilityTheory

private theorem product_binomial_bounds (cs : List ℂ) (hc : ∀ c ∈ cs, ‖c‖ ≤ 1) (x : ℝ) :
    let P := (cs.map (fun c => 1+c*(x:ℂ))).prod
    ‖P-1‖ ≤ (1+|x|)^cs.length-1 ∧
    ‖P-(1+cs.sum*(x:ℂ))‖ ≤ (1+|x|)^cs.length-1-cs.length*|x| := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have c1 := hc c (by simp)
    obtain ⟨h1,h2⟩ := ih (fun a ha => hc a (by simp [ha]))
    let P := (cs.map (fun a => 1+a*(x:ℂ))).prod
    change ‖P-1‖ ≤ _ at h1
    change ‖P-(1+cs.sum*(x:ℂ))‖ ≤ _ at h2
    have z : ‖c*(x:ℂ)‖ ≤ |x| := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]; simpa using mul_le_mul_of_nonneg_right c1 (abs_nonneg x)
    have p : ‖P‖ ≤ (1+|x|)^cs.length := by
      have h := norm_add_le (P-1) 1
      rw [sub_add_cancel,norm_one] at h; linarith
    simp only [List.map_cons,List.prod_cons,List.sum_cons,List.length_cons,Nat.cast_succ,pow_succ]
    constructor
    · change ‖(1+c*x)*P-1‖ ≤ _
      rw [show (1+c*x)*P-1=P-1+(c*x)*P by ring]
      have e := norm_add_le (P-1) ((c*x)*P)
      rw [norm_mul] at e
      nlinarith only [e,h1,mul_le_mul z p (norm_nonneg _) (abs_nonneg x)]
    · change ‖(1+c*x)*P-(1+(c+cs.sum)*x)‖ ≤ _
      rw [show (1+c*x)*P-(1+(c+cs.sum)*x)=(P-(1+cs.sum*x))+(c*x)*(P-1) by ring]
      have e := norm_add_le (P-(1+cs.sum*x)) ((c*x)*(P-1))
      rw [norm_mul] at e
      nlinarith only [e,h2,mul_le_mul z h1 (norm_nonneg _) (abs_nonneg x)]

/-- Up to the inverse total count, the Fourier numerator has a quadratic
bound with polynomial dependence on the counts. -/
theorem low_frequency_numerator (A B : ℕ) (x : ℝ)
    (hx : ((A:ℝ)+B)*|x| ≤ 1) :
    |1-((1+Complex.I*(x:ℂ))^A*(1-Complex.I*(x:ℂ))^B).re| ≤ (((A:ℝ)+B)*x)^2 := by
  let cs := List.replicate A Complex.I ++ List.replicate B (-Complex.I)
  have hc : ∀ c ∈ cs, ‖c‖ ≤ 1 := by
    intro c h
    rcases List.mem_append.mp h with h | h
    · have := List.eq_of_mem_replicate h; subst c; simp
    · have := List.eq_of_mem_replicate h; subst c; simp
  let Z := (1+Complex.I*(x:ℂ))^A*(1-Complex.I*(x:ℂ))^B
  have e : ‖Z-(1+((A:ℂ)-(B:ℂ))*Complex.I*x)‖ ≤ (1+|x|)^(A+B)-1-((A:ℝ)+B)*|x| := by
    simpa [cs,Z,List.sum_replicate,nsmul_eq_mul,sub_mul,sub_eq_add_neg,add_mul] using (product_binomial_bounds cs hc x).2
  have r := (Complex.abs_re_le_norm _).trans e
  rw [show (Z-(1+((A:ℂ)-(B:ℂ))*Complex.I*x)).re=Z.re-1 by simp [Complex.mul_re],abs_sub_comm] at r
  have t : 0≤((A:ℝ)+B)*|x| := by positivity
  have a := Real.abs_exp_sub_one_sub_id_le (by rwa [abs_of_nonneg t])
  have b := pow_le_pow_left₀ (by positivity : 0≤1+|x|) (by linarith [Real.add_one_le_exp |x|] : 1+|x|≤Real.exp |x|) (A+B)
  rw [← Real.exp_nat_mul,Nat.cast_add] at b
  change |1-Z.re| ≤ _
  rw [mul_pow] at ⊢
  have q := (le_abs_self _).trans a
  rw [mul_pow,sq_abs] at q
  linarith
end CriticalSliced.PoissonBlock

namespace CriticalSliced.PoissonBlock
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

private theorem two_region_integral (f : ℝ → ℝ) {L T C : ℝ} (hL : 0<L) (hT : 0<T) (hC : 0≤C)
    (ig : ∀ a b, IntervalIntegrable (fun t => f t/t^2) volume a b)
    (small : ∀ t, 0≤t → t≤L⁻¹ → |f t|≤L^2*t^2)
    (large : ∀ t, 0≤t → t≤T → |f t|≤C) :
    |∫ t in (0:ℝ)..T, f t/t^2| ≤ (1+C)*L := by
  have first (u : ℝ) (hu : 0≤u) (hl : u≤L⁻¹) :
      |∫ t in (0:ℝ)..u, f t/t^2| ≤ L := by
    have m := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=u) (C:=L^2)
      (f:=fun t => f t/t^2) (by
        intro t ht
        rw [uIoc_of_le hu] at ht
        rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg t),div_le_iff₀ (sq_pos_of_pos ht.1)]
        exact small t ht.1.le (ht.2.trans hl))
    rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg hu] at m
    calc
      _ ≤ L^2*u := m
      _ ≤ L^2*L⁻¹ := mul_le_mul_of_nonneg_left hl (sq_nonneg L)
      _ = L := by field_simp
  by_cases ht : T≤L⁻¹
  · nlinarith [first T hT.le ht,mul_nonneg hC hL.le]
  have ord := le_of_lt (lt_of_not_ge ht)
  have h := change_fourier_cutoff (inv_pos.mpr hL) hT hC f (by
    intro t h
    rw [uIcc_of_le ord] at h
    exact large t ((inv_pos.mpr hL).le.trans h.1) h.2)
  have hinv := (inv_anti₀ (inv_pos.mpr hL) ord)
  rw [inv_inv] at h hinv
  rw [abs_of_nonneg (sub_nonneg.mpr hinv)] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals (ig 0 L⁻¹) (ig L⁻¹ T)]
  apply (abs_add_le _ _).trans
  nlinarith [first L⁻¹ (inv_pos.mpr hL).le le_rfl,mul_nonneg hC (inv_pos.mpr hT).le]

/-- A samplewise linear bound on the magnitude of the observed Fourier integral,
including samples with zero total count. -/
theorem empirical_fourier_magnitude (A B : ℕ) {k K η : ℝ} (hk : 0<k) (hK : 0<K) (hη : 0<η) :
    let n := (A:ℝ)+B
    let T := k*Real.sqrt (η*K/(n+K))
    |∫ t in (0:ℝ)..T, (1-((1+Complex.I*((t/k:ℝ):ℂ))^A*(1-Complex.I*((t/k:ℝ):ℂ))^B).re)/t^2|
      ≤ (2+Real.exp (η*K/2))*((n+K)/k) := by
  intro n T
  let L := (n+K)/k
  have n0 : 0≤n := by dsimp [n]; positivity
  have d0 : 0<n+K := by linarith
  have l0 : 0<L := div_pos d0 hk
  have t0 : 0<T := by dsimp [T]; positivity
  rw [show 2+Real.exp (η*K/2)=1+(1+Real.exp (η*K/2)) by ring]
  apply two_region_integral _ l0 t0 (by positivity) (positivePart_integrand_integrable A B hk.ne')
  · intro t ht hcap
    have prod : L*t ≤ 1 := by simpa [mul_comm, l0.ne'] using mul_le_mul_of_nonneg_left hcap l0.le
    have compare : n*(t/k) ≤ L*t := by
      calc
        _ = n*t/k := by ring
        _ ≤ (n+K)*t/k := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) ht) hk.le
        _ = _ := by dsimp [L]; ring
    have sm := low_frequency_numerator A B (t/k) (by rw [abs_of_nonneg (div_nonneg ht hk.le)]; exact compare.trans prod)
    apply sm.trans
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg n0 (div_nonneg ht hk.le)) compare _
  · intro t ht hcap
    have bound : t/k≤Real.sqrt (η*K/(n+K)) := (div_le_iff₀ hk).mpr (by simpa [T,mul_comm] using hcap)
    have sqr := (pow_le_pow_left₀ (div_nonneg ht hk.le) bound 2).trans_eq (Real.sq_sqrt (by positivity))
    have nbound : n*(η*K/(n+K))≤η*K := by
      rw [← mul_div_assoc,div_le_iff₀ d0]; nlinarith [mul_nonneg (mul_nonneg hη.le hK.le) hK.le]
    apply (count_frequency_envelope A B (t/k)).trans
    apply add_le_add le_rfl
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left sqr n0).trans nbound) (by norm_num)
end CriticalSliced.PoissonBlock

namespace CriticalSliced.PoissonBlock
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- The actual gated estimator is controlled by the outer count. This
bound also enforces the zero-outer-count rule for tail integration. -/
theorem positivePart_outer_envelope (A B : ℕ) {k K η : ℝ}
    (hk : 0<k) (hK : 0<K) (hη : 0<η) :
    let C := 4*(1+(2+Real.exp (η*K/2))/Real.pi)/k
    |positivePartEstimate k K η A B| ≤
      C*(if B≠0 ∧ (A:ℝ)<3*((B:ℝ)+K) then (B:ℝ)+K else 0) := by
  intro C
  by_cases active : B≠0 ∧ (A:ℝ)<3*((B:ℝ)+K)
  · rw [if_pos active]
    let n := (A:ℝ)+B
    let J := ∫ t in (0:ℝ)..k*Real.sqrt (η*K/(n+K)),
      (1-((1+Complex.I*((t/k:ℝ):ℂ))^A*(1-Complex.I*((t/k:ℝ):ℂ))^B).re)/t^2
    have hJ : |J| ≤ (2+Real.exp (η*K/2))*((n+K)/k) := empirical_fourier_magnitude A B hk hK hη
    let w := max 0 (min 1 (3-(A:ℝ)/((B:ℝ)+K)))
    have w0 : 0≤w := le_max_left _ _
    have w1 : w≤1 := max_le (by norm_num) (min_le_left _ _)
    have he : positivePartEstimate k K η A B = w*(((B:ℝ)-A)/(2*k)+J/Real.pi) := by
      simp only [positivePartEstimate,if_neg active.1]; rfl
    rw [he,abs_mul,abs_of_nonneg w0]
    apply (mul_le_of_le_one_left (abs_nonneg _) w1).trans
    apply (abs_add_le _ _).trans
    rw [abs_div,abs_of_pos (mul_pos (by norm_num) hk),abs_div,abs_of_pos Real.pi_pos]
    have inner : |(B:ℝ)-A|≤n := by dsimp [n]; apply abs_le.mpr; constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) A,Nat.cast_nonneg (α:=ℝ) B]
    have upper : n+K ≤ 4*((B:ℝ)+K) := by dsimp [n]; linarith [active.2]
    have c : 0≤(2+Real.exp (η*K/2))/Real.pi := by positivity
    have h := mul_le_mul_of_nonneg_left upper c
    dsimp [C]; field_simp at hJ ⊢
    nlinarith [mul_le_mul_of_nonneg_right inner Real.pi_pos.le, mul_le_mul_of_nonneg_right upper Real.pi_pos.le,
      mul_le_mul_of_nonneg_right upper (show 0 ≤ 2+Real.exp (η*K/2) by positivity),
      mul_nonneg hK.le Real.pi_pos.le,Nat.cast_nonneg (α:=ℝ) A,Nat.cast_nonneg (α:=ℝ) B]
  · rw [if_neg active,positivePartEstimate_zero hK (by
          by_cases z : B=0
          · exact Or.inl z
          · exact Or.inr (le_of_not_gt (fun lt => active ⟨z,lt⟩))),abs_zero,mul_zero]

/-- When the inner intensity is at least sixteen times the outer intensity
plus K, the target positive part vanishes and the expected absolute error
of the implemented estimator decays exponentially. -/
theorem positivePart_rare_error (r s : ℝ≥0) {k K η : ℝ} (hk : 0<k) (hK : 0<K) (hη : 0<η)
    (sep : 16*((s:ℝ)+K) ≤ r) :
    (∫⁻ z : ℕ×ℕ, ENNReal.ofReal |positivePartEstimate k K η z.1 z.2-max (((s:ℝ)-(r:ℝ))/k) 0|
      ∂(poissonMeasure r).prod (poissonMeasure s)) ≤
      ENNReal.ofReal ((4*(1+(2+Real.exp (η*K/2))/Real.pi)/k)*(4*Real.exp (-(r:ℝ)/16))) := by
  let C := 4*(1+(2+Real.exp (η*K/2))/Real.pi)/k
  let F := fun z : ℕ×ℕ => if (z.1:ℝ)<3*((z.2:ℝ)+K) then (z.2:ℝ)+K else 0
  let P := (poissonMeasure r).prod (poissonMeasure s)
  have c0 : 0≤C := by dsimp [C]; positivity
  rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith [s.property]) hk.le)]
  simp only [sub_zero]
  calc
    _ ≤ ∫⁻ z : ℕ×ℕ, ENNReal.ofReal C*ENNReal.ofReal (F z) ∂P := by
      apply lintegral_mono
      intro z
      dsimp only
      rw [← ENNReal.ofReal_mul c0]
      apply ENNReal.ofReal_le_ofReal
      apply (positivePart_outer_envelope z.1 z.2 hk hK hη).trans
      apply mul_le_mul_of_nonneg_left _ c0
      dsimp [F]; split_ifs <;> first | rfl | positivity | tauto
    _ ≤ _ := by
      rw [lintegral_const_mul _ (measurable_of_countable _),ENNReal.ofReal_mul c0]
      exact mul_le_mul_of_nonneg_left (rare_gate_weight r s hK.le sep) zero_le
end CriticalSliced.PoissonBlock

namespace CriticalSliced.PoissonBlock
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

private theorem count_mean (s : ℝ≥0) :
    (∫⁻ n : ℕ, ENNReal.ofReal (n:ℝ) ∂poissonMeasure s)=ENNReal.ofReal s := by
  let w := fun n : ℕ => Real.exp (-(s:ℝ))*(s:ℝ)^n/n.factorial
  have w0 n : 0≤w n := by dsimp [w]; positivity
  have base : HasSum w 1 := hasSum_one_poissonMeasure s
  have recur (n : ℕ) : (n+1:ℝ)*w (n+1)=s*w n := by
    dsimp [w]; rw [Nat.factorial_succ,pow_succ]; push_cast; field_simp
  have first : HasSum (fun n : ℕ => (n:ℝ)*w n) (s:ℝ) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one,Nat.cast_zero,zero_mul,sub_zero,Nat.cast_add,Nat.cast_one,recur]
    simpa using base.mul_left (s:ℝ)
  rw [lintegral_countable' _]
  simp only [poissonMeasure_singleton,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (Nat.cast_nonneg n) (w0 n)) first.summable).symm.trans
    (congrArg ENNReal.ofReal first.tsum_eq)

/-- In the far tail the expected magnitude vanishes linearly with the
outer intensity. The bound includes zero outer intensity. -/
theorem positivePart_tail_mean (r s : ℝ≥0) {k K η : ℝ} (hk : 0<k) (hK : 0<K) (hη : 0<η) :
    (∫⁻ z : ℕ×ℕ, ENNReal.ofReal |positivePartEstimate k K η z.1 z.2|
      ∂(poissonMeasure r).prod (poissonMeasure s)) ≤
      ENNReal.ofReal ((4*(1+(2+Real.exp (η*K/2))/Real.pi)/k)*(1+K)*s) := by
  let D := (4*(1+(2+Real.exp (η*K/2))/Real.pi)/k)
  let P := (poissonMeasure r).prod (poissonMeasure s)
  have d0 : 0≤D := by dsimp [D]; positivity
  have moment : (∫⁻ z : ℕ×ℕ, ENNReal.ofReal (z.2:ℝ) ∂P)=ENNReal.ofReal s := by
    exact (measurePreserving_snd (μ:=poissonMeasure r) (ν:=poissonMeasure s)).lintegral_comp
      (measurable_of_countable (fun n : ℕ => ENNReal.ofReal (n:ℝ))) |>.trans (count_mean s)
  calc
    _ ≤ ∫⁻ z : ℕ×ℕ, ENNReal.ofReal (D*(1+K))*ENNReal.ofReal (z.2:ℝ) ∂P := by
      apply lintegral_mono; intro z
      dsimp only
      rw [← ENNReal.ofReal_mul (show 0≤D*(1+K) by positivity)]
      apply ENNReal.ofReal_le_ofReal
      apply (positivePart_outer_envelope z.1 z.2 hk hK hη).trans
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ d0
      split_ifs with h
      · have hn : 1≤(z.2:ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h.1)
        nlinarith [mul_le_mul_of_nonneg_left hn hK.le]
      · positivity
    _ = _ := by rw [lintegral_const_mul _ (measurable_of_countable _),moment,← ENNReal.ofReal_mul (show 0≤D*(1+K) by positivity)]
end CriticalSliced.PoissonBlock

namespace CriticalSliced.PoissonBlock
open MeasureTheory Set

/-- Absolute uniform bound on all positive partial sine integrals, used
for the add-one difference at a fixed cutoff. -/
theorem partial_sine_integral (R : ℝ) (hR : 0≤R) :
    |∫ x in (0:ℝ)..R, Real.sinc x| ≤ 4 := by
  have first (a : ℝ) (ha : 0≤a) (h : a≤1) : |∫ x in (0:ℝ)..a, Real.sinc x| ≤ 1 := by
    have e := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=a) (C:=1)
      (f:=Real.sinc) (fun x _ => by simpa [Real.norm_eq_abs] using Real.abs_sinc_le_one x)
    simpa [Real.norm_eq_abs,abs_of_nonneg ha] using e.trans (by simpa [abs_of_nonneg ha] using h)
  by_cases h : R≤1
  · linarith [first R hR h]
  have h1 := (lt_of_not_ge h).le
  have pos : 0<R := by linarith
  have nz (x : ℝ) (hx : x ∈ uIcc 1 R) : x ≠ 0 := by rw [uIcc_of_le h1] at hx; linarith [hx.1]
  have der (x : ℝ) (hx : x ∈ uIcc 1 R) : HasDerivAt (fun t : ℝ => t⁻¹) (-(1/x^2)) x := by
    convert! (hasDerivAt_id x).inv (nz x hx) using 1 <;> simp [div_eq_mul_inv]
  have integ : IntervalIntegrable (fun x : ℝ => -(1/x^2)) volume 1 R := by
    apply ContinuousOn.intervalIntegrable
    exact (continuousOn_const.div (continuousOn_id.pow 2) (fun x hx => pow_ne_zero _ (nz x hx))).neg
  have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a:=1) (b:=R) der
    (fun x _ => (Real.hasDerivAt_cos x).neg) integ (Real.continuous_sin.neg.neg.intervalIntegrable 1 R)
  have eq : (∫ x in (1:ℝ)..R, Real.sinc x) =
      R⁻¹*(-Real.cos R)-1⁻¹*(-Real.cos 1)-(∫ x in (1:ℝ)..R, Real.cos x/x^2) := by
    convert! parts using 1
    · apply intervalIntegral.integral_congr
      intro x hx; simp [Real.sinc_of_ne_zero (nz x hx),div_eq_mul_inv,mul_comm]
    · congr 1; apply intervalIntegral.integral_congr
      intro x _; dsimp; ring
  have tail := change_fourier_cutoff (a:=1) (b:=R) (by norm_num) pos (C:=1) (by norm_num)
    Real.cos (fun x _ => Real.abs_cos_le_one x)
  have invR : R⁻¹ ≤ 1 := by simpa using inv_anti₀ (by norm_num : (0:ℝ)<1) h1
  rw [inv_one,one_mul,abs_of_nonneg (sub_nonneg.mpr invR)] at tail
  have right : |R⁻¹*(-Real.cos R)| ≤ R⁻¹ := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr pos),abs_neg]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one R) (inv_pos.mpr pos).le
  rw [← intervalIntegral.integral_add_adjacent_intervals (Real.continuous_sinc.intervalIntegrable 0 1)
    (Real.continuous_sinc.intervalIntegrable 1 R),eq,inv_one,one_mul]
  apply (abs_add_le _ _).trans
  have e := abs_sub (R⁻¹*(-Real.cos R)) (-Real.cos 1)
  rw [abs_neg] at e
  linarith [first 1 (by norm_num) le_rfl, abs_sub (R⁻¹*(-Real.cos R)- -Real.cos 1)
    (∫ x in (1:ℝ)..R, Real.cos x/x^2),Real.abs_cos_le_one 1]
end CriticalSliced.PoissonBlock

namespace CriticalSliced.PoissonBlock

/-- Finite geometric representation of the angular amplitude. This also
defines its continuous extension at zero angle (cosine equal to one). -/
noncomputable def secantAmplitude (S : ℕ) (x : ℝ) : ℝ :=
  (∑ j ∈ Finset.range S, x⁻¹^(j+1))/(1+x)

theorem secantAmplitude_identity (S : ℕ) {x : ℝ} (hx : 0<x) :
    (1-x^2)*secantAmplitude S x=x⁻¹^S-1 := by
  have z : 1+x≠0 := by linarith
  have geom (n : ℕ) : (1-x)*(∑ j ∈ Finset.range n, x⁻¹^(j+1))=x⁻¹^n-1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,mul_add,ih,pow_succ]
      field_simp
      <;> ring
  unfold secantAmplitude
  rw [show 1-x^2=(1-x)*(1+x) by ring]
  rw [← geom S]
  field_simp

theorem secantAmplitude_antitone (S : ℕ) {x y : ℝ} (hx : 0<x) (hxy : x≤y) :
    secantAmplitude S y ≤ secantAmplitude S x := by
  unfold secantAmplitude
  apply div_le_div₀
  · positivity
  · apply Finset.sum_le_sum
    intro i _
    exact pow_le_pow_left₀ (inv_nonneg.mpr (hx.le.trans hxy)) (inv_anti₀ hx hxy) _
  · linarith
  · linarith

theorem secantAmplitude_bound (S : ℕ) {x : ℝ} (hx : 0<x) (hx1 : x≤1) :
    secantAmplitude S x ≤ S*x⁻¹^S := by
  unfold secantAmplitude
  have one : 1≤x⁻¹ := (one_le_inv₀ hx).mpr hx1
  have pt (j : ℕ) (hj : j ∈ Finset.range S) : x⁻¹^(j+1) ≤ x⁻¹^S :=
    pow_le_pow_right₀ one (Finset.mem_range.mp hj)
  have bound := Finset.sum_le_sum pt
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at bound
  apply (div_le_iff₀ (by linarith : 0<1+x)).mpr
  nlinarith [mul_nonneg (show 0≤(S:ℝ)*x⁻¹^S by positivity) hx.le]
end CriticalSliced.PoissonBlock

namespace CriticalSliced.PoissonBlock
open MeasureTheory Set

/-- A monotone weight costs at most twice its endpoint value times a
uniform bound on the primitive of the oscillatory integrand. -/
private theorem increasing_weight_integral {V M : ℝ} (hV : 0≤V) (hM : 0≤M)
    (w w' g g' : ℝ → ℝ) (hw : 0≤w 0) (hg : g 0=0)
    (dw : ∀ x ∈ uIcc 0 V, HasDerivAt w (w' x) x)
    (dg : ∀ x ∈ uIcc 0 V, HasDerivAt g (g' x) x)
    (pos : ∀ x ∈ uIcc 0 V, 0≤w' x) (bound : ∀ x ∈ uIcc 0 V, |g x|≤M)
    (iw : IntervalIntegrable w' volume 0 V) (ig : IntervalIntegrable g' volume 0 V) :
    |∫ x in (0:ℝ)..V, w x*g' x| ≤ 2*M*w V := by
  have eq := intervalIntegral.integral_mul_deriv_eq_deriv_mul dw dg iw ig
  have fg := intervalIntegral.integral_eq_sub_of_hasDerivAt dw iw
  have right : V ∈ uIcc 0 V := right_mem_uIcc
  have val : 0≤w V := by
    have h := intervalIntegral.integral_nonneg (μ:=volume) hV (fun x hx => pos x (by rwa [uIcc_of_le hV]))
    rw [fg] at h; linarith
  have rest : |∫ x in (0:ℝ)..V, w' x*g x| ≤ (w V-w 0)*M := by
    have e := intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) (a:=0) (b:=V) hV (f:=fun x => w' x*g x)
      (g:=fun x => w' x*M) (by
        apply Filter.Eventually.of_forall
        intro x hx
        have m : x ∈ uIcc 0 V := by rw [uIcc_of_le hV]; exact ⟨hx.1.le,hx.2⟩
        simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pos x m)]
        exact mul_le_mul_of_nonneg_left (bound x m) (pos x m)) (iw.mul_const _)
    simpa [intervalIntegral.integral_mul_const,Real.norm_eq_abs,fg] using e
  rw [eq,hg,mul_zero,sub_zero]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg val]
  nlinarith only [rest,mul_le_mul_of_nonneg_left (bound V right) val,mul_nonneg hw hM]

/-- The fixed-cutoff add-one sine term stays bounded independently of its
frequency for a nonnegative, increasing smooth prefactor. -/
theorem weighted_sine_integral {V D : ℝ} (hV : 0≤V) (hD : 0<D)
    (w w' : ℝ → ℝ) (hw : 0≤w 0)
    (dw : ∀ x ∈ uIcc 0 V, HasDerivAt w (w' x) x)
    (pos : ∀ x ∈ uIcc 0 V, 0≤w' x) (iw : IntervalIntegrable w' volume 0 V) :
    |∫ x in (0:ℝ)..V, w x*(D*Real.sinc (D*x))| ≤ 8*w V := by
  let F := fun u : ℝ => ∫ t in (0:ℝ)..u, Real.sinc t
  have diff (u : ℝ) : HasDerivAt F (Real.sinc u) u :=
    intervalIntegral.integral_hasDerivAt_right (Real.continuous_sinc.intervalIntegrable _ _)
      Real.continuous_sinc.aestronglyMeasurable.stronglyMeasurableAtFilter Real.continuous_sinc.continuousAt
  apply (increasing_weight_integral hV (by norm_num : 0≤(4:ℝ)) w w' (fun x => F (D*x))
    (fun x => D*Real.sinc (D*x)) hw (by simp [F]) dw _ pos _ iw _).trans_eq
  · ring
  · intro x _
    convert! (diff (D*x)).comp x ((hasDerivAt_id x).const_mul D) using 1 <;> simp [mul_comm]
  · intro x hx
    rw [uIcc_of_le hV] at hx
    exact partial_sine_integral _ (mul_nonneg hD.le hx.1)
  · apply Continuous.intervalIntegrable
    fun_prop
end CriticalSliced.PoissonBlock

namespace CriticalSliced.PoissonBlock
open MeasureTheory Set

/-- Oscillation suppresses the integral of an increasing amplitude by the
inverse frequency, with only the terminal value entering the bound. -/
theorem oscillatory_amplitude {V D : ℝ} (hV : 0≤V) (hD : D≠0)
    (w w' : ℝ → ℝ) (start : 0≤w 0)
    (dw : ∀ x ∈ uIcc 0 V, HasDerivAt w (w' x) x)
    (positive : ∀ x ∈ uIcc 0 V, 0≤w' x)
    (intw : IntervalIntegrable w' volume 0 V) :
    |∫ x in (0:ℝ)..V, w x*Real.cos (D*x)| ≤ 2*w V/|D| := by
  let g := fun x : ℝ => Real.sin (D*x)/D
  have dg (x : ℝ) : HasDerivAt g (Real.cos (D*x)) x := by
    dsimp [g]
    convert! (((Real.hasDerivAt_sin _).comp x ((hasDerivAt_id x).const_mul D)).div_const D) using 1 <;> simp [hD]
  have G (x : ℝ) : |g x| ≤ 1/|D| := by dsimp [g]; rw [abs_div]; gcongr; exact Real.abs_sin_le_one _
  have h := increasing_weight_integral hV (show 0≤1/|D| by positivity) w w' g
    (fun x => Real.cos (D*x)) start (by simp [g]) dw (fun x _ => dg x)
    positive (fun x _ => G x) intw
    ((by fun_prop : Continuous (fun x : ℝ => Real.cos (D*x))).intervalIntegrable _ _)
  exact h.trans_eq (by ring)
end CriticalSliced.PoissonBlock

namespace CriticalSliced.PoissonBlock
open MeasureTheory Set

/-- At separated counts the angular amplitude contributes at most twice
its endpoint bound divided by the count difference. -/
theorem secant_oscillation (S : ℕ) {V D : ℝ} (hV : 0<V) (hpi : V<Real.pi/2) (hD : D≠0) :
    |∫ x in (0:ℝ)..V, secantAmplitude S (Real.cos x)*Real.cos (D*x)| ≤
      2*(S*(Real.cos V)⁻¹^S)/|D| := by
  let w := fun x => secantAmplitude S (Real.cos x)
  let I := Icc 0 V
  have cospos (x : ℝ) (hx : x∈I) : 0<Real.cos x := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hx.1,Real.pi_pos],hx.2.trans_lt hpi⟩
  have smooth (x : ℝ) (hx : x∈I) : ContDiffAt ℝ 1 w x := by
    have h := (cospos x hx).ne'
    have h1 : 1+Real.cos x ≠ 0 := by linarith [cospos x hx]
    dsimp [w,secantAmplitude]
    fun_prop
  have mono : MonotoneOn w I := by
    intro x hx y hy order
    exact secantAmplitude_antitone S (cospos y hy)
      (Real.cos_le_cos_of_nonneg_of_le_pi hx.1 (by linarith [hy.2,Real.pi_pos]) order)
  let dw := derivWithin w I
  have hd (x : ℝ) (hx : x∈I) : HasDerivAt w (dw x) x := by
    have diff := (smooth x hx).differentiableAt (by norm_num)
    dsimp [dw]
    rw [diff.derivWithin (uniqueDiffOn_Icc hV x hx)]
    exact diff.hasDerivAt
  have con : ContDiffOn ℝ 1 w I := fun x hx => (smooth x hx).contDiffWithinAt
  have c : ContinuousOn dw I := con.continuousOn_derivWithin (uniqueDiffOn_Icc hV) le_rfl
  have inte : IntervalIntegrable dw volume 0 V := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hV.le]
  have e := oscillatory_amplitude hV.le hD w dw
    (by dsimp [w,secantAmplitude]; simp; positivity)
    (fun x hx => hd x (by rwa [uIcc_of_le hV.le] at hx))
    (fun x _ => mono.derivWithin_nonneg) inte
  exact e.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (secantAmplitude_bound S (cospos V ⟨hV.le,le_rfl⟩) (Real.cos_le_one _)) (by norm_num)) (abs_nonneg _))
end CriticalSliced.PoissonBlock

namespace CriticalSliced.PoissonBlock
open MeasureTheory

/-- With the actual data-dependent angular cutoff, sign separation removes
the total-count factor from the oscillatory remainder. -/
theorem separated_count_oscillation (S : ℕ) {η K D : ℝ} (hη : 0<η) (hK : 0<K)
    (hD : D≠0) (sep : (S:ℝ) ≤ 3*|D|) :
    let V := Real.arctan (Real.sqrt (η*K/((S:ℝ)+K)))
    |∫ v in (0:ℝ)..V, secantAmplitude S (Real.cos v)*Real.cos (D*v)| ≤ 6*Real.exp (η*K/2) := by
  intro V
  let x := Real.sqrt (η*K/((S:ℝ)+K))
  have xs : x^2=η*K/((S:ℝ)+K) := Real.sq_sqrt (by positivity)
  have cap : (S:ℝ)*x^2 ≤ η*K := by
    rw [xs,← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hη.le hK.le) hK.le]
  have mag : (Real.cos V)⁻¹^S ≤ Real.exp (η*K/2) := by
    change (Real.cos (Real.arctan x))⁻¹^S ≤ _
    rw [Real.cos_arctan,one_div,inv_inv]
    have e := pow_le_pow_left₀ (by positivity : 0≤1+x^2)
      (by linarith [Real.add_one_le_exp (x^2)] : 1+x^2≤Real.exp (x^2)) S
    have sqr : ((Real.sqrt (1+x^2))^S)^2=(1+x^2)^S := by rw [← pow_mul,mul_comm S, pow_mul,Real.sq_sqrt (by positivity)]
    rw [← Real.exp_nat_mul,← sqr] at e
    have bound := e.trans (Real.exp_le_exp.mpr cap)
    have ee : (Real.exp (η*K/2))^2=Real.exp (η*K) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [← ee] at bound
    nlinarith [Real.exp_pos (η*K/2),pow_nonneg (Real.sqrt_nonneg (1+x^2)) S]
  apply (secant_oscillation S (V:=V) (by dsimp [V]; positivity) (Real.arctan_lt_pi_div_two _) hD).trans
  rw [div_le_iff₀ (abs_pos.mpr hD)]
  nlinarith only [mul_le_mul_of_nonneg_left mag (Nat.cast_nonneg S),mul_le_mul_of_nonneg_right sep (Real.exp_pos (η*K/2)).le]
end CriticalSliced.PoissonBlock

namespace CriticalSliced.PoissonBlock
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- Linear-in-tail-probability bias of the implemented estimator. This
bound is suitable for integrating arbitrarily far out on the line. -/
theorem positivePart_tail_bias (r s : ℝ≥0) {k K η : ℝ} (hk : 0<k) (hK : 0<K) (hη : 0<η) :
    let C := 4*(1+(2+Real.exp (η*K/2))/Real.pi)*(1+K)+1
    |(∫ z : ℕ×ℕ, positivePartEstimate k K η z.1 z.2 ∂(poissonMeasure r).prod (poissonMeasure s))-
      max (((s:ℝ)-r)/k) 0| ≤ C*((s:ℝ)/k) := by
  intro C
  let f := fun z : ℕ×ℕ => positivePartEstimate k K η z.1 z.2
  let P := (poissonMeasure r).prod (poissonMeasure s)
  let D := 4*(1+(2+Real.exp (η*K/2))/Real.pi)/k*(1+K)
  have bound : (∫⁻ z, ENNReal.ofReal |f z| ∂P) ≤ ENNReal.ofReal (D*s) := positivePart_tail_mean r s hk hK hη
  have H : Integrable f P := ⟨(measurable_of_countable f).aestronglyMeasurable,
    (hasFiniteIntegral_iff_norm _).mpr (by simpa [Real.norm_eq_abs] using bound.trans_lt ENNReal.ofReal_lt_top)⟩
  have realBound : (∫ z, |f z| ∂P) ≤ D*s := by
    rw [← ofReal_integral_eq_lintegral_ofReal H.abs (Filter.Eventually.of_forall (fun _ => abs_nonneg _))] at bound
    exact (ENNReal.ofReal_le_ofReal_iff (by dsimp [D]; positivity)).mp bound
  have raw : |∫ z, f z ∂P| ≤ D*s := (abs_integral_le_integral_abs (f:=f) (μ:=P)).trans realBound
  have θ : max (((s:ℝ)-r)/k) 0 ≤ s/k := max_le
    (div_le_div_of_nonneg_right (by linarith [r.property]) hk.le) (by positivity)
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (le_max_right (((s:ℝ)-r)/k) 0)]
  change |∫ z, f z ∂P| + _ ≤ _
  calc
    _ ≤ D*s+(s:ℝ)/k := add_le_add raw θ
    _ = _ := by dsimp [D,C]; ring
end CriticalSliced.PoissonBlock

namespace CriticalSliced.PoissonBlock
open MeasureTheory Set

/-- Changing the cutoff after adding either count costs a bounded amount
uniformly over the two original counts. The integrand uses the new counts. -/
theorem add_one_cutoff_error (A B S : ℕ) (tot : A+B=S+1) {k K η : ℝ}
    (hk : 0<k) (hK : 1≤K) (hη : 0<η) :
    let T := fun n : ℝ => k*Real.sqrt (η*K/(n+K))
    |∫ t in T S..T ((S:ℝ)+1),
      (1-((1+Complex.I*((t/k:ℝ):ℂ))^A*(1-Complex.I*((t/k:ℝ):ℂ))^B).re)/t^2|
      ≤ (1+Real.exp (η*K/2))/(k*Real.sqrt (η*K)) := by
  intro T
  have K0 : 0<K := by linarith
  have ss : 0≤(S:ℝ) := Nat.cast_nonneg _
  let q := k*Real.sqrt (η*K)
  have qp : 0<q := by dsimp [q]; positivity
  have cut {n : ℝ} (hn : 0≤n) : T n=q/Real.sqrt (n+K) := by
    dsimp [T,q]; rw [Real.sqrt_div (by positivity)]; ring
  have h0 := cut ss
  have h1 := cut (show 0≤(S:ℝ)+1 by positivity)
  have dp : 0<Real.sqrt ((S:ℝ)+K) := by positivity
  have ord : Real.sqrt ((S:ℝ)+K) ≤ Real.sqrt ((S:ℝ)+1+K) := Real.sqrt_le_sqrt (by linarith)
  have older : T ((S:ℝ)+1)≤T S := by rw [h1,h0]; exact div_le_div_of_nonneg_left qp.le dp ord
  have c0 : 0<T S := by rw [h0]; positivity
  have c1 : 0<T ((S:ℝ)+1) := by rw [h1]; positivity
  have bd (t : ℝ) (ht : t ∈ uIcc (T S) (T ((S:ℝ)+1))) :
      |1-((1+Complex.I*((t/k:ℝ):ℂ))^A*(1-Complex.I*((t/k:ℝ):ℂ))^B).re| ≤ 1+Real.exp (η*K/2) := by
    rw [uIcc_of_ge older] at ht
    apply (count_frequency_envelope A B _).trans
    apply add_le_add le_rfl
    apply Real.exp_le_exp.mpr
    have t0 := c1.le.trans ht.1
    have small : t/k≤Real.sqrt (η*K/((S:ℝ)+K)) := (div_le_iff₀ hk).mpr (by simpa [T,mul_comm] using ht.2)
    have sqb := (pow_le_pow_left₀ (div_nonneg t0 hk.le) small 2).trans_eq (Real.sq_sqrt (by positivity))
    have cap : ((S:ℝ)+1)*(η*K/((S:ℝ)+K))≤η*K := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left hK (mul_pos hη K0).le]
    have atot : (A:ℝ)+B=(S:ℝ)+1 := by exact_mod_cast tot
    rw [atot]
    linarith [mul_le_mul_of_nonneg_left sqb (show 0≤(S:ℝ)+1 by positivity)]
  apply (change_fourier_cutoff c0 c1 (by positivity) _ bd).trans
  rw [h0,h1,inv_div,inv_div,← sub_div,abs_div,abs_of_pos qp,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ord)]
  have sq0 := Real.sq_sqrt (show 0≤(S:ℝ)+K by positivity)
  have sq1 := Real.sq_sqrt (show 0≤(S:ℝ)+1+K by positivity)
  have delta : Real.sqrt ((S:ℝ)+1+K)-Real.sqrt ((S:ℝ)+K) ≤ 1 := by
    by_contra! bad
    have p := mul_self_lt_mul_self (show 0≤Real.sqrt ((S:ℝ)+K)+1 by positivity)
      (show Real.sqrt ((S:ℝ)+K)+1 < Real.sqrt ((S:ℝ)+1+K) by linarith)
    nlinarith [Real.sqrt_nonneg ((S:ℝ)+K)]
  change _ ≤ (1+Real.exp (η*K/2))/q
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ qp.le
  simpa using mul_le_mul_of_nonneg_left delta (by positivity : 0≤1+Real.exp (η*K/2))
end CriticalSliced.PoissonBlock

namespace CriticalSliced.PoissonBlock

/-- Exact polar decomposition of the count statistic, with a signed
frequency. This identity applies before taking expectations. -/
theorem count_polar_form (A B : ℕ) (x : ℝ) :
    (1+Complex.I*(x:ℂ))^A*(1-Complex.I*(x:ℂ))^B =
    ((Real.sqrt (1+x^2):ℝ):ℂ)^(A+B) *
      Complex.exp (((((A:ℝ)-B)*Real.arctan x:ℝ):ℂ)*Complex.I) := by
  let R := Real.sqrt (1+x^2)
  let v := Real.arctan x
  have r : R≠0 := by dsimp [R]; positivity
  have c : Real.cos v=1/R := Real.cos_arctan x
  have s : Real.sin v=x/R := by simpa [v,R] using Real.sin_arctan x
  have plus : 1+Complex.I*(x:ℂ)=(R:ℂ)*Complex.exp ((v:ℂ)*Complex.I) := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,Complex.exp_re,Complex.exp_im,c,s] <;> field_simp
  have minus : 1-Complex.I*(x:ℂ)=(R:ℂ)*Complex.exp ((-v:ℝ)*Complex.I) := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,Complex.exp_re,Complex.exp_im,c,s] <;> field_simp
  rw [plus,minus,mul_pow,mul_pow,pow_add,← Complex.exp_nat_mul,← Complex.exp_nat_mul]
  rw [show (R:ℂ)^A * Complex.exp ((A:ℂ)*((v:ℂ)*Complex.I)) *
       ((R:ℂ)^B * Complex.exp ((B:ℂ)*(((-v:ℝ):ℂ)*Complex.I))) =
       ((R:ℂ)^A*(R:ℂ)^B)*(Complex.exp ((A:ℂ)*((v:ℂ)*Complex.I)) *
       Complex.exp ((B:ℂ)*(((-v:ℝ):ℂ)*Complex.I))) by ring,← Complex.exp_add]
  change _ = ((R:ℂ)^A*(R:ℂ)^B)*Complex.exp (((((A:ℝ)-B)*v:ℝ):ℂ)*Complex.I)
  simp only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_neg,Complex.ofReal_natCast]
  congr 2 <;> ring

/-- At a fixed frequency, the two nonlinear add-one increments are
opposites and depend only on the imaginary part of the old statistic. -/
theorem count_real_add_one (A B : ℕ) (x : ℝ) :
    let Z := fun a b : ℕ => (1+Complex.I*(x:ℂ))^a*(1-Complex.I*(x:ℂ))^b
    (1-(Z (A+1) B).re)-(1-(Z A B).re) = x*(Z A B).im ∧
    (1-(Z A (B+1)).re)-(1-(Z A B).re) = -x*(Z A B).im := by
  intro Z
  have p : Z (A+1) B=Z A B*(1+Complex.I*(x:ℂ)) := by dsimp [Z]; rw [pow_succ]; ring
  have m : Z A (B+1)=Z A B*(1-Complex.I*(x:ℂ)) := by dsimp [Z]; rw [pow_succ]; ring
  rw [p,m]
  simp [Complex.mul_re,Complex.mul_im] <;> ring
end CriticalSliced.PoissonBlock

namespace CriticalSliced.PoissonBlock
open MeasureTheory Set

private theorem arctan_reciprocal_error {x : ℝ} (hx : 0<x) :
    0≤1/x-1/((1+x^2)*Real.arctan x) ∧
    1/x-1/((1+x^2)*Real.arctan x) ≤ x := by
  have v := Real.arctan_pos.mpr hx
  have R := Real.sqrt_pos.mpr (show 0<1+x^2 by positivity)
  have sqr := Real.sq_sqrt (show 0≤1+x^2 by positivity)
  have low := mul_le_mul (Real.sin_le v.le) (Real.cos_le_one (Real.arctan x))
    (Real.cos_arctan_pos x).le v.le
  rw [Real.sin_arctan,Real.cos_arctan,mul_one,div_mul_div_comm,mul_one,← sq,sqr] at low
  have high := Real.le_tan v.le (Real.arctan_lt_pi_div_two x)
  rw [Real.tan_arctan] at high
  have den : 0<1+x^2 := by positivity
  constructor
  · apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le hx
    simpa [mul_comm] using (div_le_iff₀ den).mp low
  · have d := one_div_le_one_div_of_le (mul_pos den v) (mul_le_mul_of_nonneg_left high den.le)
    have eq : 1/x-1/((1+x^2)*x)=x/(1+x^2) := by field_simp; ring
    have bounded : x/(1+x^2)≤x := (div_le_iff₀ den).mpr (by nlinarith [mul_nonneg hx.le (sq_nonneg x)])
    linarith

/-- Local approximation of the imaginary Fourier integrand by the derivative
of a bounded sine integral. Its error vanishes linearly at zero. -/
theorem count_sine_primitive_error (S : ℕ) (D : ℝ) {x E : ℝ} (hx : 0<x)
    (cap : Real.exp ((S:ℝ)*x^2/2)≤E) :
    |Real.sqrt (1+x^2)^S * Real.sin (D*Real.arctan x)/x -
      D*Real.sinc (D*Real.arctan x)/(1+x^2)| ≤ ((S:ℝ)*E+1)*x := by
  let v := Real.arctan x
  let R := Real.sqrt (1+x^2)
  let y := (S:ℝ)*x^2/2
  have vp : 0<v := Real.arctan_pos.mpr hx
  have yp : 0≤y := by dsimp [y]; positivity
  have r1 : 1≤R := by dsimp [R]; exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg x])
  have e0 : 0≤E := (Real.exp_pos y).le.trans cap
  have re : R^S≤Real.exp y := by
    have h := pow_le_pow_left₀ (by positivity : 0≤1+x^2)
      (by linarith [Real.add_one_le_exp (x^2)] : 1+x^2≤Real.exp (x^2)) S
    have sr : (R^S)^2=(1+x^2)^S := by rw [← pow_mul,mul_comm S,pow_mul,Real.sq_sqrt (by positivity)]
    have se : (Real.exp y)^2=Real.exp ((S:ℝ)*x^2) := by rw [← Real.exp_nat_mul]; congr 1; dsimp [y]; push_cast; ring
    rw [← sr,← Real.exp_nat_mul,← se] at h
    nlinarith only [h, pow_nonneg (by linarith : 0≤R) S, Real.exp_pos y]
  have diff : R^S-1≤y*E := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-y)) (Real.exp_pos y).le
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
    nlinarith only [h,re,mul_le_mul_of_nonneg_left cap yp]
  have sinc : D*Real.sinc (D*v)=Real.sin (D*v)/v := by
    by_cases d : D=0
    · simp [d]
    rw [Real.sinc_of_ne_zero (mul_ne_zero d vp.ne')]; field_simp
  have err := arctan_reciprocal_error hx
  have lo : 0≤R^S/x-1/((1+x^2)*v) := by
    have h := div_le_div_of_nonneg_right (one_le_pow₀ r1 (n:=S)) hx.le
    linarith [err.1]
  have hi : R^S/x-1/((1+x^2)*v) ≤ ((S:ℝ)*E+1)*x := by
    have z : (R^S-1)/x≤((S:ℝ)*E)*x := by
      apply (div_le_iff₀ hx).mpr
      dsimp [y] at diff
      nlinarith only [diff,mul_nonneg yp e0,show 0≤(S:ℝ)*x^2*E by positivity]
    rw [sub_div] at z
    linarith [err.2]
  change |R^S*Real.sin (D*v)/x-D*Real.sinc (D*v)/(1+x^2)|≤_
  rw [sinc, show R^S*Real.sin (D*v)/x-Real.sin (D*v)/v/(1+x^2)=
    Real.sin (D*v)*(R^S/x-1/((1+x^2)*v)) by rw [div_div, mul_comm v (1+x^2)]; ring,abs_mul,abs_of_nonneg lo]
  exact (mul_le_of_le_one_left lo (Real.abs_sin_le_one _)).trans hi
end CriticalSliced.PoissonBlock

namespace CriticalSliced.PoissonBlock
open MeasureTheory Set

private theorem partial_sine_integral_signed (R : ℝ) :
    |∫ x in (0:ℝ)..R, Real.sinc x| ≤ 4 := by
  rcases le_total 0 R with hp | hn
  · exact partial_sine_integral R hp
  have eq := intervalIntegral.integral_comp_neg (a:=0) (b:=-R) Real.sinc
  simp only [Real.sinc_neg,neg_neg,neg_zero] at eq
  rw [intervalIntegral.integral_symm,← eq]
  simpa using partial_sine_integral (-R) (by linarith)

/-- Uniform, signed-frequency bound on the normalized fixed-cutoff
add-one integral. There is no factor depending on the count difference. -/
theorem fixed_count_sine_bound (S : ℕ) (D : ℝ) {X : ℝ} (hX : 0≤X) :
    |∫ x in (0:ℝ)..X, Real.sqrt (1+x^2)^S * Real.sin (D*Real.arctan x)/x| ≤
      4 + ((S:ℝ)*Real.exp ((S:ℝ)*X^2/2)+1)*X^2 := by
  let raw := fun x : ℝ => Real.sqrt (1+x^2)^S*Real.sin (D*Real.arctan x)/x
  let ref := fun x : ℝ => D*Real.sinc (D*Real.arctan x)/(1+x^2)
  let E := Real.exp ((S:ℝ)*X^2/2)
  let C := (S:ℝ)*E+1
  have C0 : 0≤C := by dsimp [C,E]; positivity
  let F := fun u : ℝ => ∫ x in (0:ℝ)..u, Real.sinc x
  have df (u : ℝ) : HasDerivAt F (Real.sinc u) u :=
    intervalIntegral.integral_hasDerivAt_right (Real.continuous_sinc.intervalIntegrable _ _)
      Real.continuous_sinc.aestronglyMeasurable.stronglyMeasurableAtFilter Real.continuous_sinc.continuousAt
  have dr (x : ℝ) : HasDerivAt (fun x : ℝ => F (D*Real.arctan x)) (ref x) x := by
    convert! (df _).comp x ((Real.hasDerivAt_arctan x).const_mul D) using 1 <;> dsimp [ref] <;> ring
  have ct : Continuous ref := by
    dsimp [ref]
    exact (continuous_const.mul (Real.continuous_sinc.comp (continuous_const.mul Real.continuous_arctan))).div
      (by fun_prop) (fun x => by positivity)
  have ir : IntervalIntegrable ref volume 0 X := ct.intervalIntegrable 0 X
  have fr := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=X) (fun x _ => dr x) ir
  have refcap : |∫ x in (0:ℝ)..X, ref x| ≤ 4 := by
    rw [fr]; simpa [F] using partial_sine_integral_signed (D*Real.arctan X)
  change |∫ x in (0:ℝ)..X, raw x| ≤ 4+C*X^2
  by_cases hraw : IntervalIntegrable raw volume 0 X
  · have bound := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=X) (C:=C*X)
      (f:=fun x => raw x-ref x) (by
        intro x hx
        rw [uIoc_of_le hX] at hx
        have square := pow_le_pow_left₀ hx.1.le hx.2 2
        have expo := Real.exp_le_exp.mpr (show (S:ℝ)*x^2/2≤S*X^2/2 by
          linarith [mul_le_mul_of_nonneg_left square (Nat.cast_nonneg (α:=ℝ) S)])
        rw [Real.norm_eq_abs]
        exact (count_sine_primitive_error S D hx.1 expo).trans (mul_le_mul_of_nonneg_left hx.2 C0))
    rw [Real.norm_eq_abs,intervalIntegral.integral_sub hraw ir,sub_zero,abs_of_nonneg hX] at bound
    have tri := abs_add_le ((∫ x in (0:ℝ)..X, raw x)-(∫ x in (0:ℝ)..X, ref x)) (∫ x in (0:ℝ)..X, ref x)
    rw [sub_add_cancel] at tri
    nlinarith only [tri,refcap,bound]
  · rw [intervalIntegral.integral_undef hraw,abs_zero]; positivity
end CriticalSliced.PoissonBlock

namespace CriticalSliced.PoissonBlock
open MeasureTheory

/-- Increment of the observed Fourier integral at the old cutoff. Either
coordinate can increase; the bound is uniform over both counts. -/
theorem fixed_cutoff_add_one (A B : ℕ) {k K η : ℝ} (hk : 0<k) (hK : 1≤K)
    (hη : 0<η) :
    let n := (A:ℝ)+B
    let T := k*Real.sqrt (η*K/(n+K))
    let J := fun a b : ℕ => ∫ t in (0:ℝ)..T,
      (1-((1+Complex.I*((t/k:ℝ):ℂ))^a*(1-Complex.I*((t/k:ℝ):ℂ))^b).re)/t^2
    let C := (4+η*K*Real.exp (η*K/2))/k
    |J (A+1) B-J A B| ≤ C ∧ |J A (B+1)-J A B| ≤ C := by
  intro n T J C
  let X := Real.sqrt (η*K/(n+K))
  let D := (A:ℝ)-B
  let Z := fun (a b : ℕ) (x : ℝ) => (1+Complex.I*(x:ℂ))^a*(1-Complex.I*(x:ℂ))^b
  let g := fun x : ℝ => Real.sqrt (1+x^2)^(A+B)*Real.sin (D*Real.arctan x)/x
  have K0 : 0<K := by linarith
  have n0 : 0≤n := by dsimp [n]; positivity
  have den : 0<n+K := by positivity
  have x0 : 0≤X := Real.sqrt_nonneg _
  have xs : X^2=η*K/(n+K) := Real.sq_sqrt (by positivity)
  have mass : (n+K)*X^2=η*K := by rw [xs]; field_simp
  have ns : n*X^2≤η*K := by nlinarith only [mass,mul_nonneg K0.le (sq_nonneg X)]
  let E := Real.exp (η*K/2)
  have e1 : 1≤E := Real.one_le_exp (by positivity)
  have small := fixed_count_sine_bound (A+B) D x0
  rw [Nat.cast_add] at small
  change |∫ x in (0:ℝ)..X, g x| ≤ 4+(n*Real.exp (n*X^2/2)+1)*X^2 at small
  have cap : |∫ x in (0:ℝ)..X, g x| ≤ 4+η*K*E := by
    have ex := Real.exp_le_exp.mpr (show n*X^2/2≤η*K/2 by linarith)
    have q1 := mul_le_mul_of_nonneg_left ex (mul_nonneg n0 (sq_nonneg X))
    have q2 : 1≤K*E := one_le_mul_of_one_le_of_one_le hK e1
    have q3 := mul_le_mul_of_nonneg_right q2 (sq_nonneg X)
    have e := congrArg (fun z : ℝ => z*E) mass
    dsimp [E] at *
    nlinarith only [small,q1,q3,e]
  have imag (x : ℝ) : (Z A B x).im=Real.sqrt (1+x^2)^(A+B)*Real.sin (D*Real.arctan x) := by
    rw [show Z A B x=_ from count_polar_form A B x,← Complex.ofReal_pow]
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,Complex.exp_ofReal_mul_I_im,D]
  let M := fun t : ℝ => (Z A B (t/k)).im/(k*t)
  have scale : (∫ t in (0:ℝ)..T, M t)=(∫ x in (0:ℝ)..X, g x)/k := by
    have eq (t : ℝ) : M t=g (t/k)/k^2 := by
      dsimp only [M,g]; rw [imag]; by_cases ht : t=0
      · simp [ht]
      · field_simp
    simp_rw [eq]
    rw [intervalIntegral.integral_div,intervalIntegral.integral_comp_div g hk.ne',smul_eq_mul,zero_div]
    change k*(∫ x in (0:ℝ)..k*X/k, g x)/k^2=_
    rw [mul_div_cancel_left₀ _ hk.ne']; field_simp
  have uniform : |∫ t in (0:ℝ)..T, M t|≤C := by
    rw [scale,abs_div,abs_of_pos hk]; exact div_le_div_of_nonneg_right cap hk.le
  have h (a b : ℕ) (e : ℝ) (inc : ∀ x, (1-(Z a b x).re)-(1-(Z A B x).re)=e*x*(Z A B x).im) :
      J a b-J A B=e*(∫ t in (0:ℝ)..T, M t) := by
    dsimp only [J]
    rw [← intervalIntegral.integral_sub (positivePart_integrand_integrable a b hk.ne' 0 T)
      (positivePart_integrand_integrable A B hk.ne' 0 T),← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [← sub_div,show (1-((1+Complex.I*((t/k:ℝ):ℂ))^a*(1-Complex.I*((t/k:ℝ):ℂ))^b).re)-
      (1-((1+Complex.I*((t/k:ℝ):ℂ))^A*(1-Complex.I*((t/k:ℝ):ℂ))^B).re)=_ from inc (t/k)]
    dsimp only [M]
    by_cases ht : t=0
    · simp [ht]
    · field_simp
  constructor
  · rw [h (A+1) B 1 (fun x => by simpa [Z] using (count_real_add_one A B x).1),one_mul]
    exact uniform
  · rw [h A (B+1) (-1) (fun x => by simpa [Z] using (count_real_add_one A B x).2),neg_one_mul,abs_neg]
    exact uniform
end CriticalSliced.PoissonBlock

namespace CriticalSliced.PoissonBlock
open MeasureTheory

/-- Untapered count estimator, evaluated at the cutoff of the observed pair. -/
noncomputable def rawPositivePart (k K η : ℝ) (A B : ℕ) : ℝ :=
  ((B:ℝ)-A)/(2*k)+(∫ t in (0:ℝ)..k*Real.sqrt (η*K/((A:ℝ)+B+K)),
    (1-((1+Complex.I*((t/k:ℝ):ℂ))^A*(1-Complex.I*((t/k:ℝ):ℂ))^B).re)/t^2)/Real.pi

/-- Pathwise bounded differences for the *whole* untapered estimator:
both the counts in the numerator and the observed cutoff change. -/
theorem rawPositivePart_add_one (A B : ℕ) {k K η : ℝ} (hk : 0<k) (hK : 1≤K) (hη : 0<η) :
    let E := Real.exp (η*K/2)
    let L := 1/(2*k)+((4+η*K*E)/k+(1+E)/(k*Real.sqrt (η*K)))/Real.pi
    |rawPositivePart k K η (A+1) B-rawPositivePart k K η A B| ≤ L ∧
    |rawPositivePart k K η A (B+1)-rawPositivePart k K η A B| ≤ L := by
  intro E L
  let T := fun n : ℝ => k*Real.sqrt (η*K/(n+K))
  let n := (A:ℝ)+B
  let f := fun (a b : ℕ) (t : ℝ) =>
    (1-((1+Complex.I*((t/k:ℝ):ℂ))^a*(1-Complex.I*((t/k:ℝ):ℂ))^b).re)/t^2
  let J := fun a b : ℕ => ∫ t in (0:ℝ)..T n, f a b t
  have fixed := fixed_cutoff_add_one A B hk hK hη
  have both (a b : ℕ) (total : a+b=A+B+1)
      (linear : |((b:ℝ)-a)-((B:ℝ)-A)|=1)
      (term : |J a b-J A B|≤(4+η*K*E)/k) :
      |rawPositivePart k K η a b-rawPositivePart k K η A B|≤L := by
    have sum : (a:ℝ)+b=n+1 := by dsimp [n]; exact_mod_cast total
    let M := ∫ t in T n..T (n+1), f a b t
    have cost : |M|≤(1+E)/(k*Real.sqrt (η*K)) := by
      have c := add_one_cutoff_error a b (A+B) total hk hK hη
      simpa only [Nat.cast_add] using c
    have split : (∫ t in (0:ℝ)..T (n+1), f a b t)=J a b+M :=
      (intervalIntegral.integral_add_adjacent_intervals (positivePart_integrand_integrable a b hk.ne' _ _)
        (positivePart_integrand_integrable a b hk.ne' _ _)).symm
    change |((b:ℝ)-a)/(2*k)+(∫ t in (0:ℝ)..T ((a:ℝ)+b), f a b t)/Real.pi-
      (((B:ℝ)-A)/(2*k)+J A B/Real.pi)|≤L
    rw [sum,split,show ((b:ℝ)-a)/(2*k)+(J a b+M)/Real.pi-(((B:ℝ)-A)/(2*k)+J A B/Real.pi)=
      (((b:ℝ)-a)-((B:ℝ)-A))/(2*k)+((J a b-J A B)+M)/Real.pi by ring]
    apply (abs_add_le _ _).trans
    rw [abs_div,linear,abs_of_pos (mul_pos (by norm_num) hk),abs_div,abs_of_pos Real.pi_pos]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add term cost)) Real.pi_pos.le)
  constructor
  · exact both _ _ (by omega) (by push_cast; ring_nf; norm_num) fixed.1
  · exact both _ _ (by omega) (by push_cast; ring_nf; norm_num) fixed.2
end CriticalSliced.PoissonBlock

namespace CriticalSliced.PoissonBlock
open MeasureTheory

private noncomputable def clippedTaper (x : ℝ) : ℝ := max 0 (min 1 (3-x))

private theorem taper_near (x y : ℝ) : |clippedTaper x-clippedTaper y|≤|x-y| := by
  unfold clippedTaper
  apply (abs_max_sub_max_le_max _ _ _ _).trans
  apply max_le
  · simp
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  apply max_le
  · simp
  rw [show 3-x-(3-y)=-(x-y) by ring,abs_neg]

private theorem taper_zero {x : ℝ} (h : 3≤x) : clippedTaper x=0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

private theorem taper_change_budget (a b : ℝ) (ha : 0≤a) (hb : 1≤b) :
    |clippedTaper ((a+1)/b)-clippedTaper (a/b)| *(a+b)≤21 ∧
    |clippedTaper (a/(b+1))-clippedTaper (a/b)| *(a+b)≤21 := by
  have b0 : 0<b := by linarith
  have b1 : 0<b+1 := by linarith
  by_cases outside : 3*(b+1)≤a
  · have old : 3≤a/b := (le_div_iff₀ b0).mpr (by linarith)
    have inner : 3≤(a+1)/b := (le_div_iff₀ b0).mpr (by linarith)
    have outer : 3≤a/(b+1) := (le_div_iff₀ b1).mpr outside
    norm_num [taper_zero old,taper_zero inner,taper_zero outer]
  have size : a+b≤7*b := by linarith
  have both {z : ℝ} (h : |z-a/b|≤3/b) : |clippedTaper z-clippedTaper (a/b)| *(a+b)≤21 := by
    have p := mul_le_mul ((taper_near z (a/b)).trans h) size (by linarith) (by positivity)
    exact p.trans_eq (by field_simp <;> norm_num)
  constructor
  · apply both
    rw [← sub_div,show a+1-a=1 by ring,abs_div,abs_one,abs_of_pos b0]
    gcongr <;> norm_num
  · apply both
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_left ha b0 (by linarith)))]
    rw [show a/b-a/(b+1)=(a/(b+1))/b by field_simp; ring]
    apply div_le_div_of_nonneg_right _ b0.le
    exact (div_le_iff₀ b1).mpr (le_of_not_ge outside)

private theorem raw_size (A B : ℕ) {k K η : ℝ} (hk : 0<k) (hK : 0<K) (hη : 0<η) :
    let U := (1+(2+Real.exp (η*K/2))/Real.pi)/k
    |rawPositivePart k K η A B|≤U*((A:ℝ)+B+K) := by
  intro U
  let n := (A:ℝ)+B
  let J := ∫ t in (0:ℝ)..k*Real.sqrt (η*K/(n+K)),
    (1-((1+Complex.I*((t/k:ℝ):ℂ))^A*(1-Complex.I*((t/k:ℝ):ℂ))^B).re)/t^2
  have h := empirical_fourier_magnitude A B hk hK hη
  change |J|≤(2+Real.exp (η*K/2))*((n+K)/k) at h
  have ab : |(B:ℝ)-A|≤n+K := by dsimp [n]; apply abs_le.mpr; constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) A,Nat.cast_nonneg (α:=ℝ) B]
  change |((B:ℝ)-A)/(2*k)+J/Real.pi|≤U*(n+K)
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_pos (mul_pos (by norm_num) hk),abs_div,abs_of_pos Real.pi_pos]
  have first : |(B:ℝ)-A|/(2*k)≤(n+K)/k := by
    rw [div_le_div_iff₀ (by positivity) hk]; nlinarith [mul_le_mul_of_nonneg_right ab hk.le, mul_nonneg (show 0≤n+K by dsimp [n]; positivity) hk.le]
  apply (add_le_add first (div_le_div_of_nonneg_right h Real.pi_pos.le)).trans_eq
  dsimp [U]; ring

/-- Uniform pathwise bounds for both add-one differences of the implemented
estimator, including the exceptional jump from zero to one outer observation. -/
theorem positivePartEstimate_add_one (A B : ℕ) {k K η : ℝ} (hk : 0<k) (hK : 1≤K) (hη : 0<η) :
    let E := Real.exp (η*K/2)
    let U := (1+(2+E)/Real.pi)/k
    let L := 1/(2*k)+((4+η*K*E)/k+(1+E)/(k*Real.sqrt (η*K)))/Real.pi
    let C := L+21*U+4*U*(1+K)
    |positivePartEstimate k K η (A+1) B-positivePartEstimate k K η A B|≤C ∧
    |positivePartEstimate k K η A (B+1)-positivePartEstimate k K η A B|≤C := by
  intro E U L C
  have K0 : 0<K := by linarith
  have U0 : 0≤U := by dsimp [U,E]; positivity
  have L0 : 0≤L := by dsimp [L,E]; positivity
  have extra : 0≤4*U*(1+K) := by positivity
  have C0 : 0≤C := by dsimp [C]; positivity
  let n := (A:ℝ)+B+K
  let w := fun a b : ℕ => clippedTaper ((a:ℝ)/((b:ℝ)+K))
  let G := rawPositivePart k K η
  have old : |G A B|≤U*n := raw_size A B hk K0 hη
  have raw := rawPositivePart_add_one A B hk hK hη
  have wbd := taper_change_budget (A:ℝ) ((B:ℝ)+K) (Nat.cast_nonneg _) (by linarith [Nat.cast_nonneg (α:=ℝ) B])
  by_cases z : B=0
  · subst B
    rw [positivePartEstimate_zero K0 (Or.inl rfl),positivePartEstimate_zero K0 (Or.inl rfl),sub_zero,abs_zero,sub_zero]
    refine ⟨C0,?_⟩
    have h := positivePart_outer_envelope A 1 hk K0 hη
    simp only [Nat.cast_one] at h
    apply h.trans
    split_ifs <;> dsimp [C,U,E] at * <;>
      nlinarith [show 4*(1+(2+Real.exp (η*K/2))/Real.pi)/k=4*((1+(2+Real.exp (η*K/2))/Real.pi)/k) by ring]
  have rep (a b : ℕ) (hb : b≠0) : positivePartEstimate k K η a b=w a b*G a b := by
    simp only [positivePartEstimate,if_neg hb]; rfl
  have bound (a b : ℕ) (hb : b≠0) (r : |G a b-G A B|≤L) (c : |w a b-w A B| *n≤21) :
      |positivePartEstimate k K η a b-positivePartEstimate k K η A B|≤C := by
    rw [rep a b hb,rep A B z,show w a b*G a b-w A B*G A B=
      w a b*(G a b-G A B)+(w a b-w A B)*G A B by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    have w0 : 0≤w a b := le_max_left _ _
    have w1 : w a b≤1 := max_le (by norm_num) (min_le_left _ _)
    rw [abs_of_nonneg w0]
    have x := (mul_le_of_le_one_left (abs_nonneg _) w1).trans r
    have y := mul_le_mul_of_nonneg_left old (abs_nonneg (w a b-w A B))
    have q := mul_le_mul_of_nonneg_right c U0
    dsimp [C]; nlinarith only [x,y,q,extra]
  constructor
  · apply bound _ _ z raw.1
    simpa [w,n,add_assoc] using wbd.1
  · apply bound _ _ (by omega) raw.2
    simpa [w,n,add_assoc,add_comm,add_left_comm] using wbd.2
end CriticalSliced.PoissonBlock

namespace CriticalSliced.PoissonBlock
open MeasureTheory Set

/-- Exact angular representation of the observed Fourier term under the
substitution t = k tan v. The endpoint at zero is included. -/
theorem count_angular_integral (A B : ℕ) {k X : ℝ} (hk : 0<k) (hX : 0≤X) :
    let V := Real.arctan X
    let D := (A:ℝ)-B
    (∫ t in (0:ℝ)..k*X,
      (1-((1+Complex.I*((t/k:ℝ):ℂ))^A*(1-Complex.I*((t/k:ℝ):ℂ))^B).re)/t^2) =
      (∫ v in (0:ℝ)..V, (1-(Real.cos v)⁻¹^(A+B)*Real.cos (D*v))/(Real.sin v)^2)/k := by
  intro V D
  let f := fun t : ℝ => (1-((1+Complex.I*((t/k:ℝ):ℂ))^A*(1-Complex.I*((t/k:ℝ):ℂ))^B).re)/t^2
  have v0 : 0≤V := Real.arctan_nonneg.mpr hX
  have vp : V<Real.pi/2 := Real.arctan_lt_pi_div_two _
  have pos (x : ℝ) (hx : x∈uIcc 0 V) : 0<Real.cos x := by
    rw [uIcc_of_le v0] at hx
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1,Real.pi_pos],hx.2.trans_lt vp⟩
  have der (x : ℝ) (hx : x∈uIcc 0 V) :
      HasDerivAt (fun y => k*Real.tan y) (k*(1/Real.cos x^2)) x :=
    (Real.hasDerivAt_tan (pos x hx).ne').const_mul k
  have ch := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g:=f)
    (HasDerivAt.continuousOn der)
    (fun x hx => der x ⟨hx.1.le,hx.2.le⟩)
    (fun x _ => show 0≤k*(1/Real.cos x^2) by positivity)
  simp only [Real.tan_zero,mul_zero,show Real.tan V=X from Real.tan_arctan X] at ch
  change (∫ t in (0:ℝ)..k*X, f t)=_
  rw [← ch,← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro x hx
  have cx := pos x hx
  have bounds : x∈Icc 0 V := by rwa [← uIcc_of_le v0]
  have ax : Real.arctan (Real.tan x)=x := Real.arctan_tan (by linarith [bounds.1,Real.pi_pos]) (bounds.2.trans_lt vp)
  have rad : Real.sqrt (1+Real.tan x^2)=(Real.cos x)⁻¹ := by
    have c := Real.cos_arctan (Real.tan x)
    rw [ax,one_div] at c
    rw [c,inv_inv]
  dsimp only [Function.comp_apply,f]
  rw [mul_div_cancel_left₀ _ hk.ne', count_polar_form,← Complex.ofReal_pow]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.exp_ofReal_mul_I_re]
  rw [ax,rad,Real.tan_eq_sin_div_cos]
  by_cases z : Real.sin x=0
  · simp [z]
  · dsimp only [D]; field_simp [cx.ne',hk.ne',z] <;> ring
end CriticalSliced.PoissonBlock

namespace CriticalSliced.PoissonBlock
open MeasureTheory Set

private theorem inverse_sine_square_gap {v : ℝ} (hv : 0<v) (hp : v<Real.pi/2) :
    0≤1/(Real.sin v)^2-1/v^2 ∧ 1/(Real.sin v)^2-1/v^2≤1 := by
  have c := Real.cos_pos_of_mem_Ioo (show v∈Ioo (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [Real.pi_pos],hp⟩)
  have s := Real.sin_pos_of_pos_of_lt_pi hv (by linarith [Real.pi_pos])
  have h := Real.le_tan hv.le hp
  rw [Real.tan_eq_sin_div_cos] at h
  have d := (le_div_iff₀ c).mp h
  have d2 := pow_le_pow_left₀ (mul_nonneg hv.le c.le) d 2
  constructor
  · exact sub_nonneg.mpr (one_div_le_one_div_of_le (sq_pos_of_pos s) (Real.sin_sq_le_sq))
  · apply (sub_le_iff_le_add).mpr
    rw [one_add_div (pow_ne_zero 2 hv.ne'),div_le_div_iff₀ (sq_pos_of_pos s) (sq_pos_of_pos hv)]
    nlinarith only [d2,congrArg (fun y : ℝ => v^2*y) (Real.sin_sq_add_cos_sq v)]

private theorem angular_metric_bound (D : ℝ) {x : ℝ} (hx : 0<x) (hp : x<Real.pi/2) :
    ‖(1-Real.cos (D*x))*(1/(Real.sin x)^2-1/x^2)‖ ≤ 2 := by
  have g := inverse_sine_square_gap hx hp
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _)),abs_of_nonneg g.1]
  exact (mul_le_mul_of_nonneg_left g.2 (sub_nonneg.mpr (Real.cos_le_one _))).trans
    (by linarith [Real.neg_one_le_cos (D*x)])

private theorem angular_metric_integrable (D : ℝ) {V : ℝ} (hV : 0≤V) (hp : V<Real.pi/2) :
    IntervalIntegrable (fun x => (1-Real.cos (D*x))*(1/(Real.sin x)^2-1/x^2)) volume 0 V := by
  apply (intervalIntegrable_const (μ:=volume) (a:=0) (b:=V) (c:=(2:ℝ))).mono_fun' (by fun_prop)
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=uIoc 0 V) measurableSet_uIoc] with x hx
  rw [uIoc_of_le hV] at hx
  exact angular_metric_bound D hx.1 (hx.2.trans_lt hp)

/-- Changing the angular denominator from sin² v to v² gives a
uniformly bounded error, independently of the count frequency. -/
theorem angular_metric_error (D : ℝ) {V : ℝ} (hV : 0≤V) (hpi : V<Real.pi/2) :
    |∫ v in (0:ℝ)..V, (1-Real.cos (D*v))*(1/(Real.sin v)^2-1/v^2)| ≤ 2*V := by
  have e := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=V) (C:=2)
    (f:=fun v : ℝ => (1-Real.cos (D*v))*(1/(Real.sin v)^2-1/v^2)) (by
      intro x hx
      rw [uIoc_of_le hV] at hx
      exact angular_metric_bound D hx.1 (hx.2.trans_lt hpi))
  simpa [Real.norm_eq_abs,abs_of_nonneg hV] using e
end CriticalSliced.PoissonBlock

namespace CriticalSliced.PoissonBlock
open MeasureTheory Set

/-- In the sign-separated regime, the empirical positive-part estimator
differs from the observed positive part by an inverse-cutoff term and
an exponential envelope independent of the observed counts. -/
theorem raw_separated_error (A B : ℕ) {k K η : ℝ} (hk : 0<k) (hK : 0<K) (hη : 0<η)
    (different : (A:ℝ)-B ≠ 0) (sep : (A:ℝ)+B ≤ 3*|(A:ℝ)-B|) :
    let X := Real.sqrt (η*K/((A:ℝ)+B+K))
    let V := Real.arctan X
    |rawPositivePart k K η A B-max (((B:ℝ)-A)/k) 0| ≤
      (2/V+2*V+6*Real.exp (η*K/2))/(Real.pi*k) := by
  intro X V
  let D := (A:ℝ)-B
  let S := A+B
  let q := fun v : ℝ => (1-Real.cos (D*v))/v^2
  let e := fun v : ℝ => (1-Real.cos (D*v))*(1/(Real.sin v)^2-1/v^2)
  let h := fun v : ℝ => secantAmplitude S (Real.cos v)*Real.cos (D*v)
  let J := fun f : ℝ → ℝ => ∫ v in (0:ℝ)..V, f v
  have x0 : 0<X := by dsimp [X]; positivity
  have v0 : 0<V := Real.arctan_pos.mpr x0
  have vp : V<Real.pi/2 := Real.arctan_lt_pi_div_two _
  have co {v : ℝ} (v1 : 0≤v) (v2 : v≤V) : 0<Real.cos v :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],v2.trans_lt vp⟩
  have iq : IntervalIntegrable q volume 0 V := by
    have val := scaled_cosine_integral D
    have ig : IntegrableOn q (Ioi 0) := Integrable.of_integral_ne_zero
      (val.trans_ne (mul_ne_zero (by positivity) (abs_ne_zero.mpr different)))
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le v0.le).mpr (ig.mono_set (by intro x hx; exact hx.1))
  have ie : IntervalIntegrable e volume 0 V := angular_metric_integrable D v0.le vp
  have ih : IntervalIntegrable h volume 0 V := by
    apply ContinuousOn.intervalIntegrable
    intro v hv
    rw [uIcc_of_le v0.le] at hv
    have cv := co hv.1 hv.2
    have cn := cv.ne'
    have nz : 1+Real.cos v ≠ 0 := by linarith
    apply ContinuousAt.continuousWithinAt
    dsimp [h,secantAmplitude]; fun_prop
  let F := fun v : ℝ => (1-(Real.cos v)⁻¹^S*Real.cos (D*v))/(Real.sin v)^2
  have decomposition : J F=J q+J e-J h := by
    unfold J
    rw [← intervalIntegral.integral_add iq ie,← intervalIntegral.integral_sub (iq.add ie) ih]
    apply intervalIntegral.integral_congr_Ioo_of_le v0.le
    intro v hv
    have sp := Real.sin_pos_of_pos_of_lt_pi hv.1 (by linarith [hv.2,Real.pi_pos])
    have idn := secantAmplitude_identity S (co hv.1.le hv.2.le)
    have sid : 1-(Real.cos v)^2=(Real.sin v)^2 := by linarith [Real.sin_sq_add_cos_sq v]
    rw [sid] at idn
    dsimp [F,q,e,h]
    rw [show (Real.cos v)⁻¹^S=1+(Real.sin v)^2*secantAmplitude S (Real.cos v) by linarith only [idn]]
    field_simp [sp.ne',hv.1.ne'] <;> ring
  have eb : |J e|≤2*V := angular_metric_error D v0.le vp
  have hb : |J h|≤6*Real.exp (η*K/2) := by
    have osc := separated_count_oscillation S hη hK different (by simpa [S] using sep)
    simpa only [S,Nat.cast_add] using osc
  have orig := count_angular_integral A B hk x0.le
  change (∫ t in (0:ℝ)..k*X, (1-((1+Complex.I*((t/k:ℝ):ℂ))^A*(1-Complex.I*((t/k:ℝ):ℂ))^B).re)/t^2)=J F/k at orig
  have trig := truncated_positive_part_bias (A:ℝ) (B:ℝ) v0
  change |((B:ℝ)-A)/2+J q/Real.pi-max ((B:ℝ)-A) 0|≤2/(Real.pi*V) at trig
  have maxscale : max (((B:ℝ)-A)/k) 0=max ((B:ℝ)-A) 0/k := by
    rw [← max_div_div_right hk.le,zero_div]
  unfold rawPositivePart
  rw [orig,decomposition,maxscale]
  let z := ((B:ℝ)-A)/2+J q/Real.pi-max ((B:ℝ)-A) 0
  rw [show ((B:ℝ)-A)/(2*k)+(J q+J e-J h)/k/Real.pi-max ((B:ℝ)-A) 0/k =
    (z+(J e-J h)/Real.pi)/k by dsimp [z]; ring,abs_div,abs_of_pos hk]
  have b0 := (abs_sub (J e) (J h)).trans (add_le_add eb hb)
  have b1 := abs_add_le z ((J e-J h)/Real.pi)
  rw [abs_div,abs_of_pos Real.pi_pos] at b1
  calc
    _ ≤ (2/(Real.pi*V)+(2*V+6*Real.exp (η*K/2))/Real.pi)/k :=
      div_le_div_of_nonneg_right (b1.trans (add_le_add trig (div_le_div_of_nonneg_right b0 Real.pi_pos.le))) hk.le
    _ = _ := by ring
end CriticalSliced.PoissonBlock

namespace CriticalSliced.PoissonBlock

/-- Samplewise price of tapering and zero-outer-count truncation. It is
bounded by a constant plus the square root of the observed total count. -/
theorem observed_taper_error (A B : ℕ) {k K η : ℝ} (hk : 0<k) (hK : 0<K)
    (hη : 0<η) (hη1 : η≤1) :
    let n := (A:ℝ)+B+K
    let E := Real.exp (η*K/2)
    let U := (1+(2+E)/Real.pi)/k
    |positivePartEstimate k K η A B-rawPositivePart k K η A B|≤
      3*K*U+(4*Real.sqrt n/Real.sqrt (η*K)+2+6*E)/(Real.pi*k) := by
  intro n E U
  let G := rawPositivePart k K η A B
  let w := if B=0 then 0 else max 0 (min 1 (3-(A:ℝ)/((B:ℝ)+K)))
  have rep : positivePartEstimate k K η A B=w*G := by
    dsimp only [positivePartEstimate,w,G,rawPositivePart]; split_ifs <;> simp
  have wb : 0≤w ∧ w≤1 := by dsimp [w]; split_ifs <;> constructor <;> first | norm_num | exact le_max_left _ _ | exact max_le (by norm_num) (min_le_left _ _)
  have small : |w*G-G|≤|G| := by
    rw [show w*G-G=(w-1)*G by ring,abs_mul]
    apply mul_le_of_le_one_left (abs_nonneg _)
    rw [abs_of_nonpos (by linarith [wb.2] : w-1≤0)]; linarith [wb.1]
  have u0 : 0≤U := by dsimp [U,E]; positivity
  have n0 : 0<n := by dsimp [n]; positivity
  have den : 0<(B:ℝ)+K := by positivity
  have e0 : 0<E := Real.exp_pos _
  rw [rep]
  by_cases low : (A:ℝ)≤2*((B:ℝ)+K)
  · by_cases z : B=0
    · subst B
      have size := raw_size A 0 hk hK hη
      have bnd : (A:ℝ)+ (0:ℕ)+K≤3*K := by push_cast at *; linarith only [low]
      apply small.trans
      apply (size.trans (mul_le_mul_of_nonneg_left bnd u0)).trans
      have p : 0≤(4*Real.sqrt n/Real.sqrt (η*K)+2+6*E)/(Real.pi*k) := by positivity
      linarith only [p,show U*(3*K)=3*K*U by ring]
    · have ratio := (div_le_iff₀ den).mpr low
      have eq : w=1 := by simp [w,z,min_eq_left (by linarith : 1≤3-(A:ℝ)/((B:ℝ)+K))]
      rw [eq,one_mul,sub_self,abs_zero]; positivity
  let X := Real.sqrt (η*K/n)
  let V := Real.arctan X
  have x0 : 0<X := by dsimp [X]; positivity
  have x1 : X≤1 := Real.sqrt_le_one.mpr ((div_le_iff₀ n0).mpr (by dsimp [n]; nlinarith [mul_le_mul_of_nonneg_right hη1 hK.le,Nat.cast_nonneg (α:=ℝ) A,Nat.cast_nonneg (α:=ℝ) B]))
  have v0 : 0<V := Real.arctan_pos.mpr x0
  have v1 : V≤1 := (by simpa [V] using Real.le_tan v0.le (Real.arctan_lt_pi_div_two X) : V≤X).trans x1
  have cv : Real.sqrt (1+X^2)≤2 := by
    have r := Real.sq_sqrt (show 0≤1+X^2 by positivity)
    nlinarith [pow_le_pow_left₀ x0.le x1 2,Real.sqrt_nonneg (1+X^2)]
  have xV : X≤2*V := by
    have sin := Real.sin_le v0.le
    change Real.sin (Real.arctan X)≤V at sin
    rw [Real.sin_arctan,div_le_iff₀ (by positivity)] at sin
    nlinarith only [sin,mul_le_mul_of_nonneg_left cv v0.le]
  have different : 0 < (A:ℝ)-B := by linarith [Nat.cast_nonneg (α:=ℝ) B]
  have sep := raw_separated_error A B hk hK hη different.ne' (by rw [abs_of_pos different]; linarith)
  rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) hk.le),sub_zero] at sep
  have inv : 2/V≤4/X := (div_le_div_iff₀ v0 x0).mpr (by linarith)
  have xx : 4/X=4*Real.sqrt n/Real.sqrt (η*K) := by dsimp [X]; rw [Real.sqrt_div (by positivity),div_div_eq_mul_div]
  rw [xx] at inv
  apply small.trans
  apply sep.trans
  change (2/V+2*V+6*E)/(Real.pi*k)≤_
  have num := div_le_div_of_nonneg_right (show 2/V+2*V+6*E ≤ 4*Real.sqrt n/Real.sqrt (η*K)+2+6*E by linarith) (mul_pos Real.pi_pos hk).le
  linarith only [num,show 0≤3*K*U by positivity]
end CriticalSliced.PoissonBlock

namespace CriticalSliced.PoissonBlock
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

private theorem abs_mean_from_lintegral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → ℝ} (mf : Measurable f) {C : ℝ} (hC : 0≤C)
    (bound : (∫⁻ z, ENNReal.ofReal |f z| ∂P)≤ENNReal.ofReal C) :
    Integrable f P ∧ |∫ z, f z ∂P|≤C := by
  have ig : Integrable f P := ⟨mf.aestronglyMeasurable,(hasFiniteIntegral_iff_norm _).mpr
    (by simpa [Real.norm_eq_abs] using bound.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal ig.abs (Filter.Eventually.of_forall (fun _ => abs_nonneg _))] at bound
  exact ⟨ig,(abs_integral_le_integral_abs (f:=f) (μ:=P)).trans ((ENNReal.ofReal_le_ofReal_iff hC).mp bound)⟩

private theorem poisson_coordinate_means (r s : ℝ≥0) :
    let P := (poissonMeasure r).prod (poissonMeasure s)
    let a := fun z : ℕ×ℕ => (z.1:ℝ)
    let b := fun z : ℕ×ℕ => (z.2:ℝ)
    (Integrable a P ∧ (∫ z, a z ∂P)=r) ∧ (Integrable b P ∧ (∫ z, b z ∂P)=s) := by
  intro P a b
  have mean (f : ℕ×ℕ → ℝ) (t : ℝ≥0) (hf : ∀ z, 0≤f z)
      (ev : (∫⁻ z, ENNReal.ofReal (f z) ∂P)=ENNReal.ofReal t) :
      Integrable f P ∧ (∫ z, f z ∂P)=t := by
    have bound : (∫⁻ z, ENNReal.ofReal |f z| ∂P)≤ENNReal.ofReal t := by simpa only [abs_of_nonneg (hf _)] using ev.le
    have ig := (abs_mean_from_lintegral (measurable_of_countable f) t.property bound).1
    rw [← ofReal_integral_eq_lintegral_ofReal ig (Filter.Eventually.of_forall hf)] at ev
    exact ⟨ig,(ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hf) t.property).mp ev⟩
  constructor
  · apply mean a r (fun _ => Nat.cast_nonneg _)
    exact (measurePreserving_fst (μ:=poissonMeasure r) (ν:=poissonMeasure s)).lintegral_comp
      (measurable_of_countable (fun n : ℕ => ENNReal.ofReal (n:ℝ))) |>.trans (count_mean r)
  · apply mean b s (fun _ => Nat.cast_nonneg _)
    exact (measurePreserving_snd (μ:=poissonMeasure r) (ν:=poissonMeasure s)).lintegral_comp
      (measurable_of_countable (fun n : ℕ => ENNReal.ofReal (n:ℝ))) |>.trans (count_mean s)

/-- Jensen bound for the observed square-root cutoff under the product
Poisson law, including zero intensities. -/
theorem expected_sqrt_count (r s : ℝ≥0) {K : ℝ} (hK : 0<K) :
    let P := (poissonMeasure r).prod (poissonMeasure s)
    let f := fun z : ℕ×ℕ => Real.sqrt ((z.1:ℝ)+z.2+K)
    Integrable f P ∧ (∫ z, f z ∂P)≤Real.sqrt ((r:ℝ)+s+K) := by
  intro P f
  let q := (r:ℝ)+s+K
  let Q := Real.sqrt q
  let g := fun z : ℕ×ℕ => (z.1:ℝ)+z.2+K
  have q0 : 0<q := by dsimp [q]; positivity
  have qp : 0<Q := Real.sqrt_pos.mpr q0
  have qs : Q^2=q := Real.sq_sqrt q0.le
  obtain ⟨⟨ia,ma⟩,⟨ib,mb⟩⟩ := poisson_coordinate_means r s
  have ig : Integrable g P := (ia.add ib).add (integrable_const K)
  have mg : (∫ z, g z ∂P)=q := by
    have iab : Integrable (fun z : ℕ×ℕ => (z.1:ℝ)+z.2) P := ia.add ib
    dsimp only [g]; rw [integral_add iab (integrable_const K),integral_add ia ib,ma,mb,integral_const,probReal_univ,one_smul]
  let l := fun z => (g z+q)/(2*Q)
  have il : Integrable l P := (ig.add (integrable_const q)).div_const _
  have pt (z) : f z≤l z := by
    have root : (f z)^2=g z := Real.sq_sqrt (show 0≤g z by dsimp [g]; positivity)
    apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) qp)).mpr
    nlinarith only [root,qs,sq_nonneg (f z-Q)]
  have fi : Integrable f P := il.mono' (measurable_of_countable f).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]; exact pt z)
  refine ⟨fi,(integral_mono fi il pt).trans_eq ?_⟩
  dsimp [l]; rw [integral_div,integral_add ig (integrable_const q),mg,integral_const,probReal_univ,one_smul]
  apply (div_eq_iff (mul_pos (by norm_num : (0:ℝ)<2) qp).ne').mpr; nlinarith only [qs]
end CriticalSliced.PoissonBlock

namespace CriticalSliced.PoissonBlock
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

private theorem raw_count_integrable (r s : ℝ≥0) {k K η : ℝ} (hk : 0<k) (hK : 0<K) (hη : 0<η) :
    Integrable (fun z : ℕ×ℕ => rawPositivePart k K η z.1 z.2) ((poissonMeasure r).prod (poissonMeasure s)) := by
  obtain ⟨⟨ia,_⟩,⟨ib,_⟩⟩ := poisson_coordinate_means r s
  apply (((ia.add ib).add (integrable_const K)).const_mul ((1+(2+Real.exp (η*K/2))/Real.pi)/k)).mono'
    (measurable_of_countable _).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact raw_size z.1 z.2 hk hK hη

/-- Bias of the actual untapered estimator with its random cutoff. -/
theorem raw_count_bias (r s : ℝ≥0) {k K η : ℝ} (hk : 0<k) (hK : 0<K)
    (hη : 0<η) (hη1 : η≤1) :
    let T := k*Real.sqrt (η*K/((r:ℝ)+s+K))
    |(∫ z : ℕ×ℕ, rawPositivePart k K η z.1 z.2 ∂(poissonMeasure r).prod (poissonMeasure s))-
      max (((s:ℝ)-r)/k) 0| ≤ 2/(Real.pi*T)+10*Real.exp (2*η*K)/(k*Real.sqrt (η*K))/Real.pi := by
  intro T
  let P := (poissonMeasure r).prod (poissonMeasure s)
  let G := fun z : ℕ×ℕ => rawPositivePart k K η z.1 z.2
  let l := fun z : ℕ×ℕ => ((z.2:ℝ)-z.1)/(2*k)
  let f := fun (z : ℕ×ℕ) (t : ℝ) => (1-((1+Complex.I*((t/k:ℝ):ℂ))^z.1*(1-Complex.I*((t/k:ℝ):ℂ))^z.2).re)/t^2
  let J := fun z => ∫ t in (0:ℝ)..T, f z t
  let d := fun z => ∫ t in T..k*Real.sqrt (η*K/((z.1:ℝ)+z.2+K)), f z t
  let R := 10*Real.exp (2*η*K)/(k*Real.sqrt (η*K))
  have hT : 0<T := by dsimp [T]; positivity
  obtain ⟨⟨ia,ma⟩,⟨ib,mb⟩⟩ := poisson_coordinate_means r s
  have il : Integrable l P := (ib.sub ia).div_const _
  have ml : (∫ z, l z ∂P)=((s:ℝ)/k-(r:ℝ)/k)/2 := by
    dsimp [l]; rw [integral_div,integral_sub ib ia,ma,mb]; ring
  have bd : (∫⁻ z, ENNReal.ofReal |d z| ∂P)≤ENNReal.ofReal R := observed_cutoff_error r s hk hK hη hη1
  obtain ⟨id',md⟩ := abs_mean_from_lintegral (measurable_of_countable d) (show 0≤R by dsimp [R]; positivity) bd
  have rep (z) : G z=l z+(J z+d z)/Real.pi := by
    dsimp only [G,rawPositivePart,l,J,d,f]
    rw [intervalIntegral.integral_add_adjacent_intervals (positivePart_integrand_integrable z.1 z.2 hk.ne' _ _)
      (positivePart_integrand_integrable z.1 z.2 hk.ne' _ _)]
  have ig : Integrable G P := raw_count_integrable r s hk hK hη
  have ij : Integrable J P := by
    apply (((ig.sub il).mul_const Real.pi).sub id').congr (Filter.Eventually.of_forall fun z => ?_)
    change (G z-l z)*Real.pi-d z=J z
    rw [rep z]; field_simp <;> ring
  have mu : (∫ z, G z ∂P)=(∫ z, l z ∂P)+((∫ z, J z ∂P)+(∫ z, d z ∂P))/Real.pi := by
    have isum : Integrable (fun z => (J z+d z)/Real.pi) P := (ij.add id').div_const _
    simp_rw [rep]; rw [integral_add il isum]
    congr 1
    rw [integral_div,integral_add ij id']
  let m := max (((s:ℝ)-r)/k) 0
  have bias : |((s:ℝ)/k-(r:ℝ)/k)/2+(∫ z, J z ∂P)/Real.pi-m|≤2/(Real.pi*T) := by
    rw [show m=max ((s:ℝ)/k-r/k) 0 by dsimp [m]; rw [sub_div]]
    exact poisson_fixed_cutoff_bias r s hk hT
  change |(∫ z, G z ∂P)-m|≤_
  rw [mu,ml]
  rw [show ((s:ℝ)/k-r/k)/2+((∫ z, J z ∂P)+(∫ z, d z ∂P))/Real.pi-m=
    (((s:ℝ)/k-r/k)/2+(∫ z, J z ∂P)/Real.pi-m)+(∫ z, d z ∂P)/Real.pi by ring]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_pos Real.pi_pos]
  exact add_le_add bias (div_le_div_of_nonneg_right md Real.pi_pos.le)
end CriticalSliced.PoissonBlock

namespace CriticalSliced.PoissonBlock
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- Expected cost of the taper, evaluated under the actual count laws. -/
theorem expected_taper_error (r s : ℝ≥0) {k K η : ℝ} (hk : 0<k) (hK : 0<K)
    (hη : 0<η) (hη1 : η≤1) :
    let P := (poissonMeasure r).prod (poissonMeasure s)
    let d := fun z : ℕ×ℕ => positivePartEstimate k K η z.1 z.2-rawPositivePart k K η z.1 z.2
    let E := Real.exp (η*K/2)
    let U := (1+(2+E)/Real.pi)/k
    Integrable d P ∧ |∫ z, d z ∂P|≤
      3*K*U+(4*Real.sqrt ((r:ℝ)+s+K)/Real.sqrt (η*K)+2+6*E)/(Real.pi*k) := by
  intro P d E U
  let q := fun z : ℕ×ℕ => Real.sqrt ((z.1:ℝ)+z.2+K)
  let a := (4/Real.sqrt (η*K))/(Real.pi*k)
  let b := 3*K*U+(2+6*E)/(Real.pi*k)
  have a0 : 0≤a := by dsimp [a]; positivity
  obtain ⟨iq,mq⟩ := expected_sqrt_count r s hK
  have ih : Integrable (fun z => a*q z+b) P := (iq.const_mul a).add (integrable_const b)
  have pt (z) : |d z|≤a*q z+b := by
    apply (observed_taper_error z.1 z.2 hk hK hη hη1).trans_eq
    dsimp [a,b,q,E,U]; ring
  have id' : Integrable d P := ih.mono' (measurable_of_countable _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact pt z)
  refine ⟨id',(abs_integral_le_integral_abs (f:=d) (μ:=P)).trans ((integral_mono id'.abs ih pt).trans ?_)⟩
  rw [integral_add (iq.const_mul a) (integrable_const b),integral_const_mul,integral_const,probReal_univ,one_smul]
  apply (add_le_add (mul_le_mul_of_nonneg_left mq a0) (le_refl b)).trans_eq
  dsimp [a,b]; ring

/-- A local bias bound uniform over the inner intensity. Only the outer
intensity enters the square root, as required for integration over tails. -/
theorem positivePart_outer_sqrt_bias (r s : ℝ≥0) {k K η : ℝ} (hk : 0<k) (hK : 0<K)
    (hη : 0<η) (hη1 : η≤1) :
    let P := (poissonMeasure r).prod (poissonMeasure s)
    let E := Real.exp (η*K/2)
    let U := (1+(2+E)/Real.pi)/k
    |(∫ z : ℕ×ℕ, positivePartEstimate k K η z.1 z.2 ∂P)-max (((s:ℝ)-r)/k) 0|≤
      (3*K+16)*U+(30*Real.sqrt ((s:ℝ)+K)/Real.sqrt (η*K)+2+6*E+
      10*Real.exp (2*η*K)/Real.sqrt (η*K))/(Real.pi*k) := by
  intro P E U
  let G := fun z : ℕ×ℕ => rawPositivePart k K η z.1 z.2
  let H := fun z : ℕ×ℕ => positivePartEstimate k K η z.1 z.2
  let m := max (((s:ℝ)-r)/k) 0
  let R := Real.sqrt (η*K)
  let Q := Real.sqrt ((r:ℝ)+s+K)
  let Y := Real.sqrt ((s:ℝ)+K)
  have u0 : 0≤U := by dsimp [U,E]; positivity
  have R0 : 0<R := by dsimp [R]; positivity
  have Y0 : 0<Y := by dsimp [Y]; positivity
  have kπ : 0<Real.pi*k := mul_pos Real.pi_pos hk
  have e0 : 0≤E := (Real.exp_pos _).le
  by_cases rare : 16*((s:ℝ)+K)≤r
  · have e := positivePart_rare_error r s hk hK hη rare
    have h := abs_mean_from_lintegral (f:=fun z => H z-m) (measurable_of_countable _) (by positivity) e
    have eq : (∫ z, H z-m ∂P)=(∫ z, H z ∂P)-m := by
      have ih : Integrable H P := (h.1.add (integrable_const (μ:=P) m)).congr
        (Filter.Eventually.of_forall fun z => show H z-m+m=H z from sub_add_cancel _ _)
      rw [integral_sub ih (integrable_const m),integral_const,probReal_univ,one_smul]
    rw [eq] at h
    have decay : Real.exp (-(r:ℝ)/16)≤1 := Real.exp_le_one_iff.mpr (by linarith [r.property])
    have more : 0≤(30*Y/R+2+6*E+10*Real.exp (2*η*K)/R)/(Real.pi*k) := by positivity
    change |(∫ z, H z ∂P)-m|≤(3*K+16)*U+_
    apply h.2.trans
    change (4*(1+(2+E)/Real.pi)/k)*(4*Real.exp (-(r:ℝ)/16))≤(3*K+16)*U+_
    rw [show 4*(1+(2+E)/Real.pi)/k=4*U by dsimp [U]; ring]
    nlinarith only [mul_le_mul_of_nonneg_left decay u0,mul_nonneg hK.le u0,more]
  have roots : Q≤5*Y := by
    have Ysq := Real.sq_sqrt (show 0≤(s:ℝ)+K by positivity)
    have Qsq := Real.sq_sqrt (show 0≤(r:ℝ)+s+K by positivity)
    dsimp [Q,Y]; nlinarith [Ysq,Qsq,not_le.mp rare,s.property,Real.sqrt_nonneg ((s:ℝ)+K),Real.sqrt_nonneg ((r:ℝ)+s+K)]
  obtain ⟨id',md⟩ := expected_taper_error r s hk hK hη hη1
  have ig : Integrable G P := raw_count_integrable r s hk hK hη
  have ih : Integrable H P := (id'.add ig).congr (Filter.Eventually.of_forall fun z => show H z-G z+G z=H z from sub_add_cancel _ _)
  rw [integral_sub ih ig] at md
  have raw := raw_count_bias r s hk hK hη hη1
  rw [Real.sqrt_div (by positivity)] at raw
  change |(∫ z, G z ∂P)-m|≤2/(Real.pi*(k*(R/Q)))+10*Real.exp (2*η*K)/(k*R)/Real.pi at raw
  have tri := abs_add_le ((∫ z, H z ∂P)-(∫ z, G z ∂P)) ((∫ z, G z ∂P)-m)
  rw [sub_add_sub_cancel] at tri
  apply tri.trans ((add_le_add md raw).trans ?_)
  change 3*K*U+(4*Q/R+2+6*E)/(Real.pi*k)+(2/(Real.pi*(k*(R/Q)))+
    10*Real.exp (2*η*K)/(k*R)/Real.pi)≤(3*K+16)*U+(30*Y/R+2+6*E+10*Real.exp (2*η*K)/R)/(Real.pi*k)
  have Q0 : 0<Q := by dsimp [Q]; positivity
  have edit : 2/(Real.pi*(k*(R/Q)))=2*Q/R/(Real.pi*k) := by field_simp
  rw [edit]
  have coef : (6*Q)/R/(Real.pi*k)≤(30*Y)/R/(Real.pi*k) :=
    div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) R0.le) kπ.le
  let C := (2+6*E+10*Real.exp (2*η*K)/R)/(Real.pi*k)
  calc
    _ = 3*K*U+((6*Q)/R/(Real.pi*k)+C) := by dsimp [C]; ring
    _ ≤ (3*K+16)*U+((30*Y)/R/(Real.pi*k)+C) := add_le_add (by nlinarith only [u0]) (add_le_add coef le_rfl)
    _ = _ := by dsimp [C]; ring
end CriticalSliced.PoissonBlock

namespace CriticalSliced.PoissonBlock
open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- Two simultaneous local bias bounds in the scale used by the transport
estimator. The inner rate is unrestricted. The second term in the minimum
vanishes with the outer intensity, even when that intensity is zero. -/
theorem positivePart_local_bias (r s : ℝ≥0) {k K η : ℝ} (hk : 0<k) (hK : 1≤K)
    (hη : 0<η) (hη1 : η≤1) :
    let H := K*Real.exp (2*η*K)
    |(∫ z : ℕ×ℕ, positivePartEstimate k K η z.1 z.2 ∂(poissonMeasure r).prod (poissonMeasure s))-
      max (((s:ℝ)-r)/k) 0| ≤
        128/(k*Real.sqrt η)*min (Real.sqrt ((s:ℝ)/K)+H) (H*s) := by
  intro H
  let L := Real.exp (2*η*K)
  let e := Real.exp (η*K/2)
  let v := Real.sqrt η
  let g := Real.sqrt K
  let Z := Real.sqrt ((s:ℝ)/K)
  have K0 : 0<K := by linarith
  have v0 : 0<v := Real.sqrt_pos.mpr hη
  have g0 : 0<g := Real.sqrt_pos.mpr K0
  have v1 : v≤1 := Real.sqrt_le_one.mpr hη1
  have g1 : 1≤g := Real.one_le_sqrt.mpr hK
  have e1 : 1≤e := Real.one_le_exp (by positivity)
  have eL : e≤L := Real.exp_le_exp.mpr (by nlinarith [mul_pos hη K0])
  have L1 := e1.trans eL
  have L0 : 0≤L := (Real.exp_pos _).le
  have H1 : 1≤H := one_le_mul_of_one_le_of_one_le hK L1
  have LH : L≤H := by change L≤K*L; simpa using mul_le_mul_of_nonneg_right hK L0
  have Z0 : 0≤Z := Real.sqrt_nonneg _
  have pi1 : 1≤Real.pi := by linarith [Real.pi_gt_three]
  let u := 1+(2+e)/Real.pi
  have u0 : 0≤u := by dsimp [u,e]; positivity
  have uL : u≤4*L := by
    have m := div_le_self (show 0≤2+e by linarith) pi1
    dsimp [u]; linarith
  have main := positivePart_outer_sqrt_bias r s hk K0 hη hη1
  have tail := positivePart_tail_bias r s hk K0 hη
  let risk := |(∫ z : ℕ×ℕ, positivePartEstimate k K η z.1 z.2 ∂(poissonMeasure r).prod (poissonMeasure s))-max (((s:ℝ)-r)/k) 0|
  change risk≤(3*K+16)*(u/k)+(30*Real.sqrt ((s:ℝ)+K)/Real.sqrt (η*K)+2+6*e+10*L/Real.sqrt (η*K))/(Real.pi*k) at main
  change risk≤(4*u*(1+K)+1)*((s:ℝ)/k) at tail
  have vg : Real.sqrt (η*K)=v*g := Real.sqrt_mul hη.le K
  have Zg : Real.sqrt (s:ℝ)=Z*g := by
    change Real.sqrt (s:ℝ)=Real.sqrt ((s:ℝ)/K)*Real.sqrt K
    rw [← Real.sqrt_mul (div_nonneg (show 0≤(s:ℝ) from s.property) K0.le),div_mul_cancel₀ _ K0.ne']
  have head : Real.sqrt ((s:ℝ)+K)≤(Z+1)*g := by
    have addroot {x y : ℝ} (hx : 0≤x) (hy : 0≤y) : Real.sqrt (x+y)≤Real.sqrt x+Real.sqrt y := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      rw [add_sq,Real.sq_sqrt hx,Real.sq_sqrt hy]
      nlinarith only [mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]
    have r : Real.sqrt ((s:ℝ)+K)≤Real.sqrt (s:ℝ)+g := addroot s.property K0.le
    rw [Zg] at r; linarith
  let F := 30*Real.sqrt ((s:ℝ)+K)/Real.sqrt (η*K)+2+6*e+10*L/Real.sqrt (η*K)
  have f0 : 0≤F := by dsimp [F,e,L]; positivity
  have fv : F*v≤30*(Z+1)+2+6*e+10*L := by
    have q := (div_le_iff₀ g0).mpr head
    have l := div_le_self L0 g1
    have e' := mul_le_mul_of_nonneg_left v1 (show 0≤2+6*e by linarith)
    have idn : F*v=30*(Real.sqrt ((s:ℝ)+K)/g)+(2+6*e)*v+10*(L/g) := by dsimp [F]; rw [vg]; field_simp; ring
    rw [idn]; linarith
  have fac : (3*K+16)*u≤76*H := by
    have a := mul_le_mul_of_nonneg_left uL (show 0≤3*K+16 by positivity)
    change _ ≤ 76*(K*L)
    nlinarith only [a,LH,show H=K*L from rfl]
  have tailc : 4*u*(1+K)+1≤33*H := by
    have a := mul_le_mul_of_nonneg_right uL (show 0≤1+K by positivity)
    change _≤33*(K*L)
    nlinarith only [a,LH,H1,show H=K*L from rfl]
  have mainv : risk*(k*v)≤128*(Z+H) := by
    change risk≤(3*K+16)*(u/k)+F/(Real.pi*k) at main
    have mg := mul_le_mul_of_nonneg_right main (mul_pos hk v0).le
    have idn : ((3*K+16)*(u/k)+F/(Real.pi*k))*(k*v)=((3*K+16)*u)*v+(F*v)/Real.pi := by field_simp <;> ring
    rw [idn] at mg
    have a := mul_le_of_le_one_right (show 0≤(3*K+16)*u by positivity) v1
    have b := div_le_self (mul_nonneg f0 v0.le) pi1
    linarith only [mg,a,b,fac,fv,eL,LH,H1,Z0]
  have tailv : risk*(k*v)≤128*(H*s) := by
    have w := mul_le_mul_of_nonneg_right tail (mul_pos hk v0).le
    have idn : (4*u*(1+K)+1)*((s:ℝ)/k)*(k*v)=(4*u*(1+K)+1)*s*v := by field_simp
    rw [idn] at w
    have a := mul_le_of_le_one_right (show 0≤(4*u*(1+K)+1)*(s:ℝ) by positivity) v1
    have ss : 0≤(s:ℝ) := s.property
    apply w.trans (a.trans ((mul_le_mul_of_nonneg_right tailc ss).trans ?_))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (show 0≤H by linarith) ss)
  change risk≤128/(k*v)*min (Z+H) (H*s)
  rw [show 128/(k*v)*min (Z+H) (H*s)=(128*min (Z+H) (H*s))/(k*v) by ring,le_div_iff₀ (mul_pos hk v0)]
  rcases le_total (Z+H) (H*s) with h|h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]
end CriticalSliced.PoissonBlock

namespace CriticalSliced.PoissonBlock
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- Absolute bias of the actual positive-part estimator at the two Poisson intensities. -/
noncomputable def hingeBias (k K η : ℝ) (r s : ℝ≥0) : ℝ :=
  |(∫ z : ℕ×ℕ, positivePartEstimate k K η z.1 z.2 ∂(poissonMeasure r).prod (poissonMeasure s))
      - max (((s:ℝ)-r)/k) 0|

/-- Both local estimates expressed as a function of the outer tail probability t.
The inner intensity is arbitrary, so this same envelope applies across the entire inner integration. -/
theorem scaled_hinge_bias (r t : ℝ≥0) {k K η : ℝ}
    (hk : 0 < k) (hK : 1 ≤ K) (hη : 0 < η) (hη1 : η ≤ 1) :
    let U := 128 / (k * Real.sqrt η)
    let H := K * Real.exp (2*η*K)
    ENNReal.ofReal (hingeBias k K η r (k.toNNReal * t)) ≤
      min (ENNReal.ofReal (U * Real.sqrt (k/K)) * (t : ℝ≥0∞) ^ (1/2:ℝ)
                + ENNReal.ofReal (U*H))
          (ENNReal.ofReal (U*H*k) * (t : ℝ≥0∞)) := by
  intro U H
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hA : 0 ≤ U * Real.sqrt (k/K) := mul_nonneg hU (Real.sqrt_nonneg _)
  have hB : 0 ≤ U*H*k := by positivity
  have half (v : ℝ≥0) : (v : ℝ≥0∞) ^ (1/2:ℝ) = ENNReal.ofReal (Real.sqrt (v:ℝ)) := by
    rw [Real.sqrt_eq_rpow]
    simpa only [ENNReal.ofReal_coe_nnreal] using
      (@ENNReal.ofReal_rpow_of_nonneg (v:ℝ) (1/2) v.property (by norm_num))
  have L := positivePart_local_bias r (k.toNNReal*t) hk hK hη hη1
  change hingeBias k K η r (k.toNNReal*t) ≤ U * min (Real.sqrt ((↑(k.toNNReal*t):ℝ)/K)+H)
    (H*(↑(k.toNNReal*t):ℝ)) at L
  have hs : (↑(k.toNNReal*t) : ℝ)=k*(t:ℝ) := by simp [Real.toNNReal_of_nonneg hk.le]
  rw [hs] at L
  have hsqrt : Real.sqrt (k*(t:ℝ)/K)=Real.sqrt (k/K)*Real.sqrt (t:ℝ) := by
    rw [show k*(t:ℝ)/K=(k/K)*(t:ℝ) by ring,Real.sqrt_mul (div_nonneg hk.le hK0.le)]
  rw [hsqrt] at L
  refine le_min ?_ ?_
  · have a := L.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hU)
    rw [half, ← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_add (mul_nonneg hA (Real.sqrt_nonneg _)) (mul_nonneg hU hH)]
    exact ENNReal.ofReal_le_ofReal (by linarith only [a])
  · rw [show (t : ℝ≥0∞) = ENNReal.ofReal (t:ℝ) by simp, ← ENNReal.ofReal_mul hB]
    have b := L.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hU)
    exact ENNReal.ofReal_le_ofReal (by linarith only [b])

/-- The radial bias integral for the actual random-cutoff Poisson estimator. -/
theorem hingeBias_radial {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : AEMeasurable X μ) (hX0 : 0 ≤ᵐ[μ] X) (inner : ℝ → ℝ≥0)
    {p a R k K η : ℝ} (hp : 0 < p) (ha : 0 < a) (haR : a ≤ R)
    (hk : 0 < k) (hK : 1 ≤ K) (hη : 0 < η) (hη1 : η ≤ 1) :
    let U := 128/(k*Real.sqrt η)
    let H := K*Real.exp (2*η*K)
    let S := (∫⁻ ω, ENNReal.ofReal (X ω ^ (2*p)) ∂μ) / ENNReal.ofReal (2*p)
    (∫⁻ y in Ioi 0, ENNReal.ofReal (y ^ (p-1)) *
      ENNReal.ofReal (hingeBias k K η (inner y) (k.toNNReal * (μ {ω | y<X ω}).toNNReal))) ≤
      ENNReal.ofReal (U*Real.sqrt (k/K)) *
        (ENNReal.ofReal (a^p/p) + ENNReal.ofReal (Real.log (R/a)) ^ (1/2:ℝ) * S^(1/2:ℝ)) +
      ENNReal.ofReal (U*H)*ENNReal.ofReal (R^p/p) +
      ENNReal.ofReal (U*H*k)*(S/ENNReal.ofReal (R^p)) := by
  intro U H S
  apply TranCritical.integratedBias μ hX hX0 hp ha haR
  intro y _
  simpa only [ENNReal.coe_toNNReal (measure_ne_top _ _)] using
    scaled_hinge_bias (inner y) (μ {ω | y<X ω}).toNNReal hk hK hη hη1

end CriticalSliced.PoissonBlock

namespace CriticalSliced.PoissonBlock
open Real

/-- The moment-adapted cutoffs have exactly the scale prescribed by the critical law. -/
theorem radial_cutoff_identities {p J k : ℝ} (hp : 1 ≤ p) (hJ : 0 < J) (hk : 1 ≤ k) :
    let a := J ^ (1/p)
    let R := a * k ^ (1/(2*p))
    0 < a ∧ a ≤ R ∧ a ^ p = J ∧ R ^ p = J * Real.sqrt k ∧
      Real.log (R/a) ≤ Real.log k := by
  intro a R
  have p0 : 0 < p := by linarith
  have k0 : 0 < k := by linarith
  have a0 : 0 < a := Real.rpow_pos_of_pos hJ _
  have q0 : 0 ≤ 1/(2*p) := by positivity
  have q1 : 1/(2*p) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have pow1 : 1 ≤ k^(1/(2*p)) := Real.one_le_rpow hk q0
  have ap : a ^ p = J := by dsimp [a]; rw [← Real.rpow_mul hJ.le, one_div_mul_cancel p0.ne', Real.rpow_one]
  have Rp : R ^ p = J * Real.sqrt k := by
    dsimp only [R]
    rw [Real.mul_rpow a0.le (Real.rpow_nonneg k0.le _), ap,
      ← Real.rpow_mul k0.le, Real.sqrt_eq_rpow]
    congr 2
    field_simp
  refine ⟨a0, (le_mul_of_one_le_right a0.le pow1), ap, Rp, ?_⟩
  rw [show R/a=k^(1/(2*p)) by dsimp [R]; field_simp, Real.log_rpow k0]
  exact mul_le_of_le_one_left (Real.log_nonneg hk) q1

/-- If the bandwidth equals log(log k) and the exponential rate is small,
the extra K sqrt(K) factor is absorbed by sqrt(log k). -/
theorem bandwidth_remainder {k K η : ℝ} (hk : 0 < Real.log k)
    (hK : K = Real.log (Real.log k)) (hlarge : 128 ≤ K) (hη' : η ≤ 1/16) :
    K * Real.exp (2*η*K) * Real.sqrt K ≤ Real.sqrt (Real.log k) := by
  have K0 : 0 < K := by linarith
  have KK : Real.sqrt K ≤ K := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
  have hpow : K^2 ≤ Real.exp (3*K/8) := by
    have h3 := Real.pow_div_factorial_le_exp (3*K/8) (show 0≤3*K/8 by positivity) 3
    norm_num [Nat.factorial] at h3
    nlinarith only [h3, mul_nonneg (show 0≤K-128 by linarith) (sq_nonneg K), sq_nonneg K, hlarge]
  have he : 2*η*K ≤ K/8 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hη') K0.le]
  have hR : Real.sqrt (Real.log k) = Real.exp (K/2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hk, ← hK]
    congr 1
    ring
  rw [hR]
  calc
    _ ≤ (K*K) * Real.exp (K/8) := by
      calc
        _ = (K * Real.sqrt K) * Real.exp (2*η*K) := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left KK K0.le) (Real.exp_le_exp.mpr he)
          (Real.exp_pos _).le (mul_nonneg K0.le K0.le)
    _ ≤ Real.exp (3*K/8)*Real.exp (K/8) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      simpa only [pow_two] using hpow
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end CriticalSliced.PoissonBlock

namespace CriticalSliced.PoissonBlock
open MeasureTheory Set
open scoped NNReal ENNReal

/-- At the critical moment scale, the radial integral of the exact estimator bias
is linear in J. The bound applies to any inner intensity profile. -/
theorem hingeBias_sup_moment_rate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : AEMeasurable X μ) (hX0 : 0 ≤ᵐ[μ] X)
    {p J k K η : ℝ} (hp : 1 ≤ p) (hJ : 0 < J) (hk : 1 ≤ k)
    (hK : 1 ≤ K) (hη : 0 < η) (hη1 : η ≤ 1)
    (hmom : (∫⁻ ω, ENNReal.ofReal (X ω ^ (2*p)) ∂μ) ≤ ENNReal.ofReal (J^2)) :
    (∫⁻ y in Ioi 0, ENNReal.ofReal (y ^ (p-1)) *
      (⨆ r : ℝ≥0, ENNReal.ofReal (hingeBias k K η r (k.toNNReal * (μ {ω | y<X ω}).toNNReal)))) ≤
    ENNReal.ofReal ((128/Real.sqrt η)*J*((1+Real.sqrt (Real.log k))/Real.sqrt (k*K) +
        2*(K*Real.exp (2*η*K))/Real.sqrt k)) := by
  let a := J^(1/p)
  let R := a*k^(1/(2*p))
  let H := K*Real.exp (2*η*K)
  let U := 128/(k*Real.sqrt η)
  let S := (∫⁻ ω, ENNReal.ofReal (X ω ^ (2*p)) ∂μ) / ENNReal.ofReal (2*p)
  obtain ⟨ha,haR,haP,hRP,hlog⟩ := radial_cutoff_identities hp hJ hk
  change 0 < a at ha
  change a ≤ R at haR
  change a^p = J at haP
  change R^p = J * Real.sqrt k at hRP
  change Real.log (R/a) ≤ Real.log k at hlog
  have p0 : 0 < p := by linarith
  have k0 : 0 < k := by linarith
  have K0 : 0 < K := by linarith
  have u0 : 0 ≤ U := by dsimp [U]; positivity
  have H0 : 0 ≤ H := by dsimp [H]; positivity
  have hR0 := ha.trans_le haR
  have half : (0:ℝ) ≤ 1/2 := by norm_num
  have hsqrt (x : ℝ) (hx : 0 ≤ x) :
      (ENNReal.ofReal x) ^ (1/2:ℝ) = ENNReal.ofReal (Real.sqrt x) := by
    rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hx half]
  have hS : S ≤ ENNReal.ofReal (J^2) := by
    apply le_trans _ hmom
    dsimp [S]
    rw [div_eq_mul_inv]
    apply mul_le_of_le_one_right zero_le
    apply ENNReal.inv_le_one.mpr
    exact ENNReal.one_le_ofReal.mpr (by linarith)
  have hSq : S ^ (1/2:ℝ) ≤ ENNReal.ofReal J := by
    calc
      _ ≤ (ENNReal.ofReal (J^2)) ^ (1/2:ℝ) := ENNReal.rpow_le_rpow hS half
      _ = _ := by rw [hsqrt _ (sq_nonneg _),Real.sqrt_sq hJ.le]
  have haB : ENNReal.ofReal (a^p/p) ≤ ENNReal.ofReal J :=
    ENNReal.ofReal_le_ofReal (by rw [haP]; exact div_le_self hJ.le hp)
  have hRB : ENNReal.ofReal (R^p/p) ≤ ENNReal.ofReal (J*Real.sqrt k) :=
    ENNReal.ofReal_le_ofReal (by rw [hRP]; exact div_le_self (by positivity) hp)
  have hLB : (ENNReal.ofReal (Real.log (R/a))) ^ (1/2:ℝ) ≤ ENNReal.ofReal (Real.sqrt (Real.log k)) := by
    rw [← hsqrt (Real.log k) (Real.log_nonneg hk)]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hlog) half
  have hdB : S / ENNReal.ofReal (R^p) ≤ ENNReal.ofReal (J/Real.sqrt k) := by
    calc
      _ ≤ ENNReal.ofReal (J^2) / ENNReal.ofReal (R^p) := by gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hR0 _), hRP]
        congr 1
        field_simp
  let A := U*Real.sqrt (k/K)
  let D := U*H
  let B := U*H*k
  calc
    _ ≤ ENNReal.ofReal A*(ENNReal.ofReal (a^p/p) + (ENNReal.ofReal (Real.log (R/a))) ^ (1/2:ℝ) * S^(1/2:ℝ)) +
        ENNReal.ofReal D*ENNReal.ofReal (R^p/p) + ENNReal.ofReal B*(S/ENNReal.ofReal (R^p)) := by
      apply TranCritical.integratedBias μ hX hX0 p0 ha haR
      intro y _
      apply iSup_le
      intro r
      simpa only [ENNReal.coe_toNNReal (measure_ne_top _ _)] using
        scaled_hinge_bias r (μ {ω | y<X ω}).toNNReal k0 hK hη hη1
    _ ≤ ENNReal.ofReal A*(ENNReal.ofReal J + ENNReal.ofReal (Real.sqrt (Real.log k)) * ENNReal.ofReal J) +
        ENNReal.ofReal D*ENNReal.ofReal (J*Real.sqrt k) + ENNReal.ofReal B * ENNReal.ofReal (J/Real.sqrt k) := by gcongr
    _ = ENNReal.ofReal (A*(J+Real.sqrt (Real.log k)*J) + D*(J*Real.sqrt k) + B*(J/Real.sqrt k)) := by
      have A0 : 0 ≤ A := mul_nonneg u0 (Real.sqrt_nonneg _)
      have D0 : 0 ≤ D := mul_nonneg u0 H0
      have B0 : 0 ≤ B := mul_nonneg D0 k0.le
      simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul]
    _ = _ := by
      congr 1
      dsimp [A,D,B,U,H]
      rw [Real.sqrt_mul k0.le K,Real.sqrt_div k0.le K]
      have sk := Real.sq_sqrt k0.le
      have sk' := Real.sqrt_pos.mpr k0
      have sK' := Real.sqrt_pos.mpr K0
      have sη' := Real.sqrt_pos.mpr hη
      generalize hs : Real.sqrt k = v at sk sk' ⊢
      rw [← sk]
      field_simp <;> ring

end CriticalSliced.PoissonBlock

namespace CriticalSliced.PoissonBlock
open MeasureTheory Set
open scoped NNReal ENNReal

/-- Explicit critical order for the radial integral, uniform in the entire
inner intensity, at bandwidth log(log k). -/
theorem hingeBias_critical_rate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : AEMeasurable X μ) (hX0 : 0 ≤ᵐ[μ] X)
    {p J k K η : ℝ} (hp : 1≤p) (hJ : 0<J) (hk : 1≤k) (hlog : 1≤Real.log k)
    (hK : K=Real.log (Real.log k)) (hlarge : 128≤K) (hη : 0<η) (hη1 : η≤1/16)
    (hmom : (∫⁻ ω, ENNReal.ofReal (X ω ^ (2*p)) ∂μ) ≤ ENNReal.ofReal (J^2)) :
    (∫⁻ y in Ioi 0, ENNReal.ofReal (y ^ (p-1)) *
      (⨆ r : ℝ≥0, ENNReal.ofReal (hingeBias k K η r (k.toNNReal*(μ {ω | y<X ω}).toNNReal)))) ≤
      ENNReal.ofReal ((512/Real.sqrt η)*J*Real.sqrt (Real.log k/(k*K))) := by
  have hk0 : 0<k := by linarith
  have hK0 : 0<K := by linarith
  have hL : 0<Real.log k := by linarith
  have h := bandwidth_remainder hL hK hlarge hη1
  apply (hingeBias_sup_moment_rate μ hX hX0 hp hJ hk (by linarith) hη (by linarith) hmom).trans
  apply ENNReal.ofReal_le_ofReal
  rw [Real.sqrt_div hL.le, Real.sqrt_mul hk0.le]
  let L := Real.sqrt (Real.log k)
  let a := Real.sqrt k
  let b := Real.sqrt K
  let c := 128/Real.sqrt η
  let A := K*Real.exp (2*η*K)
  have L1 : 1≤L := by simpa [L] using Real.sqrt_le_sqrt hlog
  have a0 : 0<a := Real.sqrt_pos.mpr hk0
  have b0 : 0<b := Real.sqrt_pos.mpr hK0
  have c0 : 0≤c := by dsimp [c]; positivity
  have bg : A/a ≤ L/(a*b) := by
    apply (div_le_div_iff₀ a0 (mul_pos a0 b0)).mpr
    change A*b≤L at h
    nlinarith only [mul_le_mul_of_nonneg_right h a0.le]
  have sm : (1+L)/(a*b) ≤ (2*L)/(a*b) := div_le_div_of_nonneg_right (by linarith) (mul_pos a0 b0).le
  have coeff : 512/Real.sqrt η=4*c := by dsimp [c]; ring
  rw [coeff]
  change c*J*((1+L)/(a*b)+2*A/a) ≤ (4*c)*J*(L/(a*b))
  have bnd : (1+L)/(a*b)+2*A/a ≤ 4*(L/(a*b))  := by
    rw [mul_div_assoc 2 L] at sm
    rw [mul_div_assoc 2 A]
    linarith only [bg,sm]
  nlinarith only [mul_le_mul_of_nonneg_left bnd (mul_nonneg c0 hJ.le)]

end CriticalSliced.PoissonBlock

namespace CriticalSliced.PoissonBlock
open MeasureTheory Set
open scoped NNReal ENNReal Interval

/-- The inner triangular cross-section, also valid for the singular exponent 1<p<2. -/
lemma triangular_weight {p y : ℝ} (hp : 1 < p) (hy : 0 < y) :
    (∫⁻ x in Ioc (-y) y, ENNReal.ofReal ((y-x)^(p-2))) =
      ENNReal.ofReal (2^(p-1)/(p-1)) * ENNReal.ofReal (y^(p-1)) := by
  have he : -1 < p-2 := by linarith
  have hny : -y ≤ y := by linarith
  have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 2*y) (b := 0) he).comp_sub_left y
  rw [show y-2*y = -y by ring, sub_zero] at hi
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (-y) y)] fun x : ℝ => (y-x)^(p-2) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun x hx => Real.rpow_nonneg (sub_nonneg.mpr hx.2) _
  rw [← ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le hny).mp hi) hn,
    ← intervalIntegral.integral_of_le hny, intervalIntegral.integral_comp_sub_left (fun v : ℝ => v^(p-2)) y,
    sub_self, show y - -y = 2*y by ring, integral_rpow (Or.inl he), show p-2+1=p-1 by ring,
    Real.zero_rpow (by linarith : p-1 ≠ 0), sub_zero, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hy.le,
    ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg (by norm_num) _) (by linarith))]
  congr 1
  ring

/-- Integrated local estimation bias on a full transport half-plane. The inner
Poisson intensity may depend on both thresholds. -/
theorem hingeBias_triangular {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : AEMeasurable X μ) (hX0 : 0 ≤ᵐ[μ] X) (inner : ℝ → ℝ → ℝ≥0)
    {p J k K η : ℝ} (hp : 1 < p) (hJ : 0 < J) (hk : 1 ≤ k) (hK : 1 ≤ K)
    (hη : 0 < η) (hη1 : η ≤ 1)
    (hmom : (∫⁻ ω, ENNReal.ofReal (X ω ^ (2*p)) ∂μ) ≤ ENNReal.ofReal (J^2)) :
    (∫⁻ y in Ioi 0, ∫⁻ x in Ioc (-y) y, ENNReal.ofReal ((y-x)^(p-2)) *
      ENNReal.ofReal (hingeBias k K η (inner x y) (k.toNNReal*(μ {ω | y < X ω}).toNNReal))) ≤
    ENNReal.ofReal (2^(p-1)/(p-1)) * ENNReal.ofReal ((128/Real.sqrt η)*J*
      ((1+Real.sqrt (Real.log k))/Real.sqrt (k*K) + 2*(K*Real.exp (2*η*K))/Real.sqrt k)) := by
  let E (y : ℝ) := ⨆ r : ℝ≥0, ENNReal.ofReal (hingeBias k K η r (k.toNNReal*(μ {ω | y<X ω}).toNNReal))
  let C := ENNReal.ofReal (2^(p-1)/(p-1))
  calc
    _ ≤ ∫⁻ y in Ioi 0, C * (ENNReal.ofReal (y^(p-1)) * E y) := by
      apply setLIntegral_mono' measurableSet_Ioi
      intro y hy
      calc
        _ ≤ ∫⁻ x in Ioc (-y) y, ENNReal.ofReal ((y-x)^(p-2)) * E y :=
          lintegral_mono fun x => mul_le_mul_of_nonneg_left
            (le_iSup (fun r : ℝ≥0 => ENNReal.ofReal (hingeBias k K η r (k.toNNReal*(μ {ω | y<X ω}).toNNReal))) (inner x y)) zero_le
        _ = _ := by
          rw [lintegral_mul_const _ (by fun_prop), triangular_weight hp hy, mul_assoc]
    _ = C * ∫⁻ y in Ioi 0, ENNReal.ofReal (y^(p-1)) * E y := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul_of_nonneg_left (hingeBias_sup_moment_rate μ hX hX0 hp.le hJ hk hK hη hη1 hmom) zero_le

end CriticalSliced.PoissonBlock

namespace CriticalSliced.Ranks
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal BigOperators

/-- Unconditional expected mass of a single uniform rank among M+1 positions. -/
theorem poisson_reciprocal (k : ℝ≥0) (hk : 0 < k) :
    (∫ m : ℕ, ((m:ℝ)+1)⁻¹ ∂poissonMeasure k) =
      (1-Real.exp (-(k:ℝ)))/(k:ℝ) := by
  have hk0 : (k:ℝ) ≠ 0 := (show (0:ℝ)<k from hk).ne'
  let f (m : ℕ) : ℝ := Real.exp (-(k:ℝ)) * (k:ℝ)^m / m.factorial
  have hsum : HasSum f 1 := hasSum_one_poissonMeasure k
  have hshift := hsum.summable.sum_add_tsum_nat_add 1
  have ht : (∑' m : ℕ, f (m+1)) = 1-Real.exp (-(k:ℝ)) := by
    simpa [f, hsum.tsum_eq] using (eq_sub_of_add_eq' (hshift.trans hsum.tsum_eq))
  rw [integral_poissonMeasure]
  calc
    _ = ∑' m : ℕ, f (m+1) / (k:ℝ) := by
      congr 1
      funext m
      dsimp only [f, smul_eq_mul]
      rw [pow_succ, Nat.factorial_succ]
      push_cast
      have hm : (m.factorial:ℝ) ≠ 0 := by positivity
      have hn : (m:ℝ)+1 ≠ 0 := by positivity
      field_simp [hk0,hm,hn]
    _ = _ := by simp only [div_eq_mul_inv, tsum_mul_right, ht]

theorem poisson_reciprocal_le (k : ℝ≥0) (hk : 0 < k) :
    (∫ m : ℕ, ((m:ℝ)+1)⁻¹ ∂poissonMeasure k) ≤ (k:ℝ)⁻¹ := by
  rw [poisson_reciprocal k hk, ← one_div]
  gcongr
  linarith [Real.exp_pos (-(k:ℝ))]

/-- Each order statistic indexed by rank divided by six occurs six times in a full block. -/
lemma sum_blocks_six (b : ℕ → ℝ) (n : ℕ) :
    (∑ r ∈ Finset.range (6*n), b (r/6)) = 6 * ∑ j ∈ Finset.range n, b j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have h : (∑ z ∈ Finset.range 6, b ((6*n+z)/6))=6*b n := by
      calc
        _ = ∑ _z ∈ Finset.range 6, b n := Finset.sum_congr rfl fun z hz => by
          have hz' := Finset.mem_range.mp hz
          congr 1
          omega
        _ = _ := by simp
    rw [h, Finset.sum_range_succ]
    ring

/-- Uniform-rank bound. The first H ranks may use the sample maximum and the
rest use an ordinary order statistic indexed by rank divided by six. -/
theorem rank_cutoff_sum (M H : ℕ) {w : ℝ} (hw : 0 ≤ w) {b : ℕ → ℝ} (hb : ∀ i, 0 ≤ b i) :
    (∑ r ∈ Finset.range (M+1), if r<H then w else b (r/6)) ≤
      H*w + 6 * ∑ j ∈ Finset.range (M+1), b j := by
  have hi : (∑ r ∈ Finset.range (M+1), if r<H then w else 0) ≤ (H:ℝ)*w := by
    calc
      _ ≤ ∑ r ∈ Finset.range (max (M+1) H), (if r<H then w else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _))
          (fun i _ _ => by split_ifs <;> positivity)
      _ = (H:ℝ)*w := by
        rw [← Finset.sum_filter]
        have he : (Finset.range (max (M+1) H)).filter (fun r => r<H) = Finset.range H := by
          ext r
          simp only [Finset.mem_filter,Finset.mem_range]
          exact ⟨And.right,fun h => ⟨h.trans_le (le_max_right _ _),h⟩⟩
        simp [he]
  have ht : (∑ r ∈ Finset.range (M+1), b (r/6)) ≤ 6 * ∑ j ∈ Finset.range (M+1), b j := by
    rw [← sum_blocks_six]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun i _ _ => hb _)
  apply le_trans _ (add_le_add hi ht)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r _
  by_cases h : r<H <;> simp [h,hb]

end CriticalSliced.Ranks

namespace CriticalSliced.Ranks
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal BigOperators

private noncomputable def countMass (k : ℝ≥0) (m : ℕ) : ℝ := (poissonMeasure k).real {m}
private noncomputable def countPrefix (k : ℝ≥0) (n : ℕ) : ℝ := ∑ i ∈ range n, countMass k i

private lemma count_recurrence (k : ℝ≥0) (n : ℕ) :
    ((n:ℝ)+1)*countMass k (n+1) = (k:ℝ)*countMass k n := by
  simp only [countMass,poissonMeasure_real_singleton, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  have hf : (n.factorial:ℝ) ≠ 0 := by positivity
  field_simp

private lemma count_first_prefix (k : ℝ≥0) (n : ℕ) :
    (∑ i ∈ range (n+1), (i:ℝ)*countMass k i) = (k:ℝ)*countPrefix k n := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one, count_recurrence, countPrefix, Finset.mul_sum]

private lemma count_prefix_le_one (k : ℝ≥0) (n : ℕ) : countPrefix k n ≤ 1 := by
  have hs : HasSum (countMass k) 1 := by
    change HasSum (fun i : ℕ => (poissonMeasure k).real {i}) 1
    simpa only [poissonMeasure_real_singleton] using (hasSum_one_poissonMeasure k)
  exact (hs.summable.sum_le_tsum (range n) (fun i _ => measureReal_nonneg)).trans_eq hs.tsum_eq

/-- The precise truncated crossing coefficient in the telescoping proof of the
one-dimensional Poisson Poincaré inequality, with the boundary term retained. -/
theorem poisson_crossing_identity (k : ℝ≥0) (j N : ℕ) (hjN : j ≤ N) :
    (∑ a ∈ range (j+1), ∑ b ∈ Ico (j+1) (N+1),
      (poissonMeasure k).real {a} * (poissonMeasure k).real {b} * ((b:ℝ) - a)) =
    (k:ℝ) * ((poissonMeasure k).real {j} * (∑ a ∈ range (N+1), (poissonMeasure k).real {a}) -
          (∑ a ∈ range (j+1), (poissonMeasure k).real {a}) * (poissonMeasure k).real {N}) := by
  let w := countMass k
  let F := countPrefix k
  change (∑ a ∈ range (j+1), ∑ b ∈ Ico (j+1) (N+1), w a * w b * ((b:ℝ)-a)) =
    (k:ℝ)*(w j*F (N+1)-F (j+1)*w N)
  have hj : j+1 ≤ N+1 := Nat.succ_le_succ hjN
  have hB : (∑ b ∈ Ico (j+1) (N+1), w b) = F (N+1)-F (j+1) := sum_Ico_eq_sub _ hj
  have h1 : (∑ b ∈ Ico (j+1) (N+1), (b:ℝ)*w b) = (k:ℝ)*(F N-F j) := by
    rw [sum_Ico_eq_sub _ hj, count_first_prefix k N, count_first_prefix k j, mul_sub]
  have term (a : ℕ) : (∑ b ∈ Ico (j+1) (N+1), w a*w b*((b:ℝ)-a)) =
      w a*((k:ℝ)*(F N-F j)) - ((a:ℝ)*w a)*(F (N+1)-F (j+1)) := by
    rw [← h1, ← hB, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro b _
    ring
  simp_rw [term]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, count_first_prefix k j]
  change F (j+1)*((k:ℝ)*(F N-F j)) - ((k:ℝ)*F j)*(F (N+1)-F (j+1)) = _
  have succF (z : ℕ) : F (z+1) = F z + w z := Finset.sum_range_succ _ _
  rw [succF N, succF j]
  ring

theorem poisson_crossing_bound (k : ℝ≥0) (j N : ℕ) (hjN : j ≤ N) :
    (∑ a ∈ range (j+1), ∑ b ∈ Ico (j+1) (N+1),
      (poissonMeasure k).real {a} * (poissonMeasure k).real {b} * ((b:ℝ)-a)) ≤
    (k:ℝ) * (poissonMeasure k).real {j} := by
  rw [poisson_crossing_identity k j N hjN]
  apply mul_le_mul_of_nonneg_left _ k.2
  apply le_trans (sub_le_self _ (mul_nonneg (Finset.sum_nonneg (fun _ _ => measureReal_nonneg)) measureReal_nonneg))
  exact mul_le_of_le_one_right measureReal_nonneg (count_prefix_le_one k (N+1))

end CriticalSliced.Ranks

namespace CriticalSliced.Ranks
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal BigOperators

private lemma rank_telescoping (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    (f b - f a)^2 ≤ ((b:ℝ)-a) * ∑ j ∈ Ico a b, (f (j+1)-f j)^2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := Ico a b) (f := fun j : ℕ => f (j+1)-f j)
  have tel : (∑ j ∈ Ico a b, (f (j+1)-f j)) = f b-f a := by
    rw [sum_Ico_eq_sub _ hab, sum_range_sub, sum_range_sub]
    ring
  simpa only [tel, Nat.card_Ico, Nat.cast_sub hab] using h

/-- Finite Poisson Poincaré bound in pair-difference form. It includes the
truncated tail without normalizing the restriction of the Poisson law. -/
theorem poisson_pair_energy_bound (k : ℝ≥0) (N : ℕ) (f : ℕ → ℝ) :
    (∑ a ∈ range (N+1), ∑ b ∈ range (N+1), if a<b then
      (poissonMeasure k).real {a} * (poissonMeasure k).real {b} * (f b-f a)^2 else 0) ≤
      (k:ℝ) * ∑ j ∈ range (N+1), (poissonMeasure k).real {j} * (f (j+1)-f j)^2 := by
  classical
  let q (a : ℕ) := (poissonMeasure k).real {a}
  let D (j : ℕ) := (f (j+1)-f j)^2
  let W (a b j : ℕ) : ℝ := if a ≤ j ∧ j < b then q a*q b*((b:ℝ)-a) else 0
  let S := range (N+1)
  have point (a b : ℕ) (hb : b ∈ S) :
      (if a<b then q a*q b*(f b-f a)^2 else 0) ≤ ∑ j ∈ S, W a b j * D j := by
    by_cases hab : a<b
    · rw [if_pos hab]
      calc
        _ ≤ q a*q b*(((b:ℝ)-a)*∑ j ∈ Ico a b, D j) :=
          mul_le_mul_of_nonneg_left (rank_telescoping f hab.le) (mul_nonneg measureReal_nonneg measureReal_nonneg)
        _ = ∑ j ∈ S, W a b j * D j := by
          have e : S.filter (fun j => a≤j ∧ j<b) = Ico a b := by
            have hb' := mem_range.mp hb
            ext j
            simp only [S,mem_filter,mem_range,mem_Ico]
            omega
          rw [← e, ← mul_assoc, mul_sum, sum_filter]
          apply sum_congr rfl
          intro j _
          by_cases h : a≤j ∧ j<b <;> simp [W,h]
    · have w (j : ℕ) : W a b j = 0 := if_neg (fun h => hab (h.1.trans_lt h.2))
      simp [hab,w]
  have coeff (j : ℕ) (hj : j ∈ S) : (∑ a ∈ S, ∑ b ∈ S, W a b j) ≤ (k:ℝ)*q j := by
    have hj' := mem_range.mp hj
    have lo : S.filter (fun a => a≤j) = range (j+1) := by
      ext a
      simp only [S,mem_filter,mem_range]
      omega
    have hi : S.filter (fun b => j<b) = Ico (j+1) (N+1) := by
      ext b
      simp only [S,mem_filter,mem_range,mem_Ico]
      omega
    have inner (a : ℕ) : (∑ b ∈ S, W a b j) = if a≤j then
        ∑ b ∈ Ico (j+1) (N+1), q a*q b*((b:ℝ)-a) else 0 := by
      by_cases h : a≤j
      · rw [if_pos h, ← hi, sum_filter]
        simp only [W,h,true_and]
      · simp [W,h]
    simp_rw [inner]
    rw [← sum_filter, lo]
    exact poisson_crossing_bound k j N (by omega)
  calc
    _ ≤ ∑ a ∈ S, ∑ b ∈ S, ∑ j ∈ S, W a b j * D j :=
      sum_le_sum fun a _ => sum_le_sum fun b hb => point a b hb
    _ = ∑ j ∈ S, (∑ a ∈ S, ∑ b ∈ S, W a b j)*D j := by
      simp_rw [sum_mul]
      calc
        _ = ∑ a ∈ S, ∑ j ∈ S, ∑ b ∈ S, W a b j * D j := by
          exact sum_congr rfl fun a _ => sum_comm
        _ = _ := sum_comm
    _ ≤ ∑ j ∈ S, ((k:ℝ)*q j)*D j :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (coeff j hj) (sq_nonneg _)
    _ = _ := by simp only [D,q,S,mul_sum,mul_assoc]

end CriticalSliced.Ranks

namespace CriticalSliced.Ranks
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal BigOperators

/-- The two independent copies of a Poisson count give the sharp add-one
Dirichlet form after summing their squared differences over ordered pairs. -/
theorem poisson_pair_poincare (k : ℝ≥0) (f : ℕ → ℝ) :
    (∑' z : ℕ×ℕ, ENNReal.ofReal (if z.1 < z.2 then
       (poissonMeasure k).real {z.1}*(poissonMeasure k).real {z.2}*(f z.2-f z.1)^2 else 0)) ≤
      (k:ℝ≥0∞) * ∫⁻ j : ℕ, ENNReal.ofReal ((f (j+1)-f j)^2) ∂poissonMeasure k := by
  classical
  let q (j : ℕ) := (poissonMeasure k).real {j}
  let D (j : ℕ) := (f (j+1)-f j)^2
  let W (a b : ℕ) : ℝ := if a<b then q a*q b*(f b-f a)^2 else 0
  have w0 (a b : ℕ) : 0≤W a b := by
    dsimp [W]
    split_ifs
    · exact mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) (sq_nonneg _)
    · rfl
  let s (N : ℕ) := (range (N+1)) ×ˢ (range (N+1))
  have full (t : Finset (ℕ×ℕ)) : ∃ N, t⊆s N := by
    refine ⟨t.sup (fun z => max z.1 z.2), ?_⟩
    intro z hz
    have hv := le_sup (f := fun z : ℕ×ℕ => max z.1 z.2) hz
    exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  change (∑' z : ℕ×ℕ, ENNReal.ofReal (W z.1 z.2)) ≤ _
  rw [ENNReal.tsum_eq_iSup_sum' s full,lintegral_countable']
  apply iSup_le
  intro N
  have idw (j : ℕ) : ENNReal.ofReal (q j*D j) = ENNReal.ofReal (D j) * poissonMeasure k {j} := by
    rw [ENNReal.ofReal_mul (show 0≤q j from measureReal_nonneg),mul_comm]
    simp [q,measureReal_def]
  calc
    _ = ENNReal.ofReal (∑ a ∈ range (N+1), ∑ b ∈ range (N+1), W a b) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => w0 z.1 z.2), Finset.sum_product]
    _ ≤ ENNReal.ofReal ((k:ℝ)*∑ j ∈ range (N+1), q j*D j) :=
      ENNReal.ofReal_le_ofReal (poisson_pair_energy_bound k N f)
    _ = (k:ℝ≥0∞) * ∑ j ∈ range (N+1), (ENNReal.ofReal (D j) * poissonMeasure k {j}) := by
      calc
        _ = ENNReal.ofReal (k:ℝ) * ENNReal.ofReal (∑ j ∈ range (N+1), q j*D j) :=
          @ENNReal.ofReal_mul (k:ℝ) _ k.property
        _ = _ := by
          rw [ENNReal.ofReal_sum_of_nonneg (f := fun i => q i*D i) (fun i _ => mul_nonneg measureReal_nonneg (sq_nonneg _))]
          simp_rw [idw]
          simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (ENNReal.summable.sum_le_tsum _ (fun _ _ => zero_le)) zero_le

end CriticalSliced.Ranks

namespace CriticalSliced.Ranks
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- The Poisson Poincaré inequality for an arbitrary square-integrable
function of the count, in the extended nonnegative normalization. -/
theorem poisson_count_variance (k : ℝ≥0) (f : ℕ → ℝ) (hf : MemLp f 2 (poissonMeasure k)) :
    evariance f (poissonMeasure k) ≤ (k:ℝ≥0∞) *
      ∫⁻ j : ℕ, ENNReal.ofReal ((f (j+1)-f j)^2) ∂poissonMeasure k := by
  let μ := poissonMeasure k
  let F (z : ℕ×ℕ) := f z.1 - f z.2
  let V (z : ℕ×ℕ) := ENNReal.ofReal (if z.1 < z.2 then
      μ.real {z.1}*μ.real {z.2}*(f z.2-f z.1)^2 else 0)
  have iF := hf.integrable (by norm_num : (1:ℝ≥0∞)≤2)
  have mF : MemLp F 2 (μ.prod μ) := (hf.comp_fst μ).sub (hf.comp_snd μ)
  have zeroF : (∫ z, F z ∂μ.prod μ) = 0 := by
    dsimp [F]
    rw [integral_sub (iF.comp_fst μ) (iF.comp_snd μ),integral_fun_fst,integral_fun_snd,sub_self]
  have realVar : variance F (μ.prod μ) = variance f μ + variance f μ := by
    simpa only [F,sub_eq_add_neg,Pi.neg_apply,variance_neg] using variance_add_prod hf hf.neg
  have extVar : evariance F (μ.prod μ) = evariance f μ + evariance f μ := by
    rw [← mF.ofReal_variance_eq,realVar,ENNReal.ofReal_add (variance_nonneg f μ) (variance_nonneg f μ),hf.ofReal_variance_eq]
  have pm (a b : ℕ) : (μ.prod μ) {(a,b)} = μ {a}*μ {b} := by
    rw [← Set.singleton_prod_singleton,Measure.prod_prod]
  have mass (a b : ℕ) : ENNReal.ofReal (μ.real {a}*μ.real {b}*(f b-f a)^2) =
      ENNReal.ofReal ((f a-f b)^2) * (μ {a}*μ {b}) := by
    rw [ENNReal.ofReal_mul (mul_nonneg measureReal_nonneg measureReal_nonneg),ENNReal.ofReal_mul measureReal_nonneg]
    simp only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [show (f b-f a)^2=(f a-f b)^2 by ring,mul_comm]
  have mass' (a b : ℕ) : ENNReal.ofReal ((F (a,b))^2) * (μ.prod μ) {(a,b)} = V (a,b)+V (b,a) := by
    rw [pm]
    rcases lt_trichotomy a b with hab|hab|hab
    · simp [V,F,hab,not_lt_of_gt hab,mass]
    · subst b; simp [F,V]
    · simp only [V,if_neg (not_lt_of_gt hab),if_pos hab,ENNReal.ofReal_zero,zero_add,mass]
      dsimp [F]
      rw [show (f b-f a)^2=(f a-f b)^2 by ring,mul_comm (μ {b})]
  have symmSum : (∑' z : ℕ×ℕ, V z.swap) = ∑' z : ℕ×ℕ, V z := (Equiv.prodComm ℕ ℕ).tsum_eq V
  have e : evariance f μ + evariance f μ = (∑' z, V z)+(∑' z, V z) := by
    rw [← extVar,evariance_eq_lintegral_ofReal,zeroF]
    simp only [sub_zero,lintegral_countable']
    calc
      _ = ∑' z : ℕ×ℕ, (V z+V z.swap) := tsum_congr fun ⟨a,b⟩ => mass' a b
      _ = _ := by rw [ENNReal.tsum_add,symmSum]
  have ev : evariance f μ = ∑' z, V z := by
    rw [← two_mul,← two_mul] at e
    exact (ENNReal.mul_right_inj (by norm_num : (2:ℝ≥0∞)≠0) (by norm_num : (2:ℝ≥0∞)≠⊤)).mp e
  rw [ev]
  exact poisson_pair_poincare k f

end CriticalSliced.Ranks

namespace CriticalSliced.Ranks
open Finset
open CriticalSliced.PoissonBlock

/-- The positive part of the j-th descending observation, set to zero beyond the sample. -/
noncomputable def positiveOrder {n : ℕ} (Y : Fin n → ℝ) (j : ℕ) : ℝ :=
  if h : j<n then max (Y ⟨j,h⟩) 0 else 0

noncomputable def rankHeight {n : ℕ} (Y : Fin n → ℝ) (H r : ℕ) : ℝ :=
  positiveOrder Y (if r<H then 0 else r/6)

private lemma positiveOrder_nonneg {n : ℕ} (Y : Fin n → ℝ) (j : ℕ) :
    0 ≤ positiveOrder Y j := by unfold positiveOrder; split_ifs <;> simp

/-- Removing the observation at index i from a descending tuple leaves at
least i observations above any threshold strictly smaller than that observation.
Equal sample values are allowed. -/
lemma rank_le_leave_one_tail {n : ℕ} (Y : Fin n → ℝ) (hY : Antitone Y)
    (i : Fin n) {x : ℝ} (hx : x < Y i) :
    i.val ≤ (univ.filter (fun j => j≠i ∧ x<Y j)).card := by
  classical
  have h := (Tuple.lt_card_gt_iff_apply_gt_of_antitone (j := i) hY).mpr hx
  let s := univ.filter (fun j => x<Y j)
  have hi : i ∈ s := by simp [s,hx]
  have he : univ.filter (fun j => j≠i ∧ x<Y j) = s.erase i := by
    ext j
    simp [s]
  rw [he,card_erase_of_mem hi]
  change i.val < s.card at h
  omega

/-- A nonzero bounded difference in the first sample forces the threshold to
lie below the rank-adapted order statistic of the second sample. -/
theorem inner_increment_rank_support {n : ℕ} (Y : Fin n → ℝ) (hY : Antitone Y)
    {y k K η : ℝ} (r H A : ℕ) (hrA : r≤A) (hK : 0<K) (hH : 6*(K+2)≤(H:ℝ))
    (hchange : positivePartEstimate k K η (A+1) (univ.filter (fun j => y<Y j)).card ≠
      positivePartEstimate k K η A (univ.filter (fun j => y<Y j)).card) :
    y < rankHeight Y H r := by
  let B := (univ.filter (fun j => y<Y j)).card
  change positivePartEstimate k K η (A+1) B ≠ positivePartEstimate k K η A B at hchange
  have Bpos : 0<B := by
    by_contra! h
    have hB : B=0 := by omega
    exact hchange ((positivePartEstimate_zero hK (Or.inl hB)).trans (positivePartEstimate_zero hK (Or.inl hB)).symm)
  have hA : (A:ℝ) < 3*((B:ℝ)+K) := by
    by_contra! h
    have hh : 3*((B:ℝ)+K) ≤ ((A+1:ℕ):ℝ) := by push_cast; linarith
    exact hchange ((positivePartEstimate_zero hK (Or.inr hh)).trans (positivePartEstimate_zero hK (Or.inr h)).symm)
  let j : ℕ := if r<H then 0 else r/6
  have hjB : j<B := by
    dsimp [j]
    split_ifs with h
    · exact Bpos
    · have hR : (H:ℝ) ≤ r := by exact_mod_cast (Nat.le_of_not_gt h)
      have hR' : (r:ℝ) ≤ A := by exact_mod_cast hrA
      have hD : ((r/6:ℕ):ℝ)*6 ≤ r := by exact_mod_cast Nat.div_mul_le_self r 6
      exact_mod_cast (show ((r/6:ℕ):ℝ)<B by linarith)
  have hBn : B≤n := by dsimp [B]; simpa using (card_filter_le univ (fun j => y<Y j))
  have hjn := hjB.trans_le hBn
  have hgt : y < Y ⟨j,hjn⟩ := (Tuple.lt_card_gt_iff_apply_gt_of_antitone (j := ⟨j,hjn⟩) hY).mp hjB
  change y < positiveOrder Y j
  simpa only [positiveOrder,dif_pos hjn] using hgt.trans_le (le_max_left _ 0)

/-- Summing the rank-truncated height over the possible inner ranks costs only
H+6 times the sum of outer moments, independently of both sample sizes. -/
theorem rankHeight_moment_sum {n : ℕ} (Y : Fin n → ℝ) (M H : ℕ) {q : ℝ} (hq : 0<q) :
    (∑ r ∈ range (M+1), (rankHeight Y H r)^q) ≤
      ((H:ℝ)+6)*∑ i : Fin n, (max (Y i) 0)^q := by
  classical
  let b (j : ℕ) := (positiveOrder Y j)^q
  let T := ∑ i : Fin n, (max (Y i) 0)^q
  have b0 (j : ℕ) : 0≤b j := Real.rpow_nonneg (positiveOrder_nonneg _ _) _
  have bz (j : ℕ) (hj : n≤j) : b j=0 := by simp [b,positiveOrder, Nat.not_lt.mpr hj, Real.zero_rpow hq.ne']
  have hb (s : ℕ) : ∑ j ∈ range s, b j ≤ T := by
    have hfull : ∑ j ∈ range n,b j = T := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply sum_congr rfl
      intro i _
      simp [b,positiveOrder,i.isLt]
    rw [← hfull]
    rcases le_total s n with h|h
    · exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ => b0 i)
    · exact (sum_subset (range_mono h) (fun i _ hnot => bz i (Nat.le_of_not_gt fun hf => hnot (mem_range.mpr hf)))).symm.le
  have bmax : b 0≤T := by simpa using hb 1
  have hcut := rank_cutoff_sum M H (b0 0) b0
  have he (r : ℕ) : (rankHeight Y H r)^q = if r<H then b 0 else b (r/6) := by
    by_cases h : r<H <;> simp [rankHeight,h,b]
  simp_rw [he]
  change _ ≤ ((H:ℝ)+6)*T
  apply hcut.trans
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left bmax (Nat.cast_nonneg _)) (mul_le_mul_of_nonneg_left (hb (M+1)) (by norm_num))

end CriticalSliced.Ranks

namespace CriticalSliced.Ranks
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

private lemma poisson_cast_integral (k : ℝ≥0) :
    (∫ m : ℕ, (m:ℝ) ∂poissonMeasure k) = (k:ℝ) := by
  let w := fun m : ℕ => Real.exp (-(k:ℝ))*(k:ℝ)^m/m.factorial
  have h : HasSum w 1 := hasSum_one_poissonMeasure k
  have recurrence (m : ℕ) : ((m:ℝ)+1)*w (m+1) = (k:ℝ)*w m := by
    dsimp [w]
    rw [Nat.factorial_succ,pow_succ]
    push_cast
    field_simp
  have h1 : HasSum (fun m : ℕ => (m:ℝ)*w m) (k:ℝ) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [sum_range_one,Nat.cast_zero,zero_mul,sub_zero,Nat.cast_add,Nat.cast_one,recurrence]
    simpa using h.mul_left (k:ℝ)
  rw [integral_poissonMeasure]
  simpa only [w,smul_eq_mul,mul_comm] using h1.tsum_eq

/-- Averaging the number of outer points against the reciprocal number of
possible inner ranks gives an exact factor strictly below one. -/
theorem poisson_rank_factor (k : ℝ≥0) (hk : 0<k) :
    (∫ z : ℕ×ℕ, ((z.1:ℝ)+1)⁻¹ * z.2 ∂(poissonMeasure k).prod (poissonMeasure k)) =
      1-Real.exp (-(k:ℝ)) := by
  rw [integral_prod_mul (fun a : ℕ => ((a:ℝ)+1)⁻¹) (fun b : ℕ => (b:ℝ)), poisson_reciprocal k hk, poisson_cast_integral, div_mul_cancel₀ _ (show (k:ℝ)≠0 from ne_of_gt hk)]

/-- The rank moment budget integrates under the actual i.i.d. product law
of a sample of arbitrary size, with a deterministic empirical ordering. -/
theorem iid_order_budget (ν : Measure ℝ) [IsProbabilityMeasure ν] (n M H : ℕ) {q : ℝ} (hq : 0<q)
    (perm : (Fin n → ℝ) → Equiv.Perm (Fin n)) :
    (∫⁻ x : Fin n → ℝ, ENNReal.ofReal (∑ r ∈ range (M+1),
      (rankHeight (fun i => x (perm x i)) H r)^q) ∂Measure.pi (fun _ : Fin n => ν)) ≤
      ENNReal.ofReal ((H:ℝ)+6) * ((n:ℝ≥0∞)*∫⁻ y : ℝ, ENNReal.ofReal ((max y 0)^q) ∂ν) := by
  let f (z : ℝ) := ENNReal.ofReal ((max z 0)^q)
  let P := Measure.pi (fun _ : Fin n => ν)
  have mF : Measurable f := by dsimp [f]; fun_prop
  have he (i : Fin n) : (∫⁻ x : Fin n → ℝ, f (x i) ∂P) = ∫⁻ y, f y ∂ν :=
    (measurePreserving_eval (fun _ : Fin n => ν) i).lintegral_comp mF
  calc
    _ ≤ ∫⁻ x : Fin n → ℝ, ENNReal.ofReal ((H:ℝ)+6) * ∑ i, f (x i) ∂P := by
      apply lintegral_mono
      intro x
      have hb := rankHeight_moment_sum (fun i => x (perm x i)) M H hq
      rw [Equiv.sum_comp (perm x) (fun i => (max (x i) 0)^q)] at hb
      have hu := ENNReal.ofReal_le_ofReal hb
      rwa [ENNReal.ofReal_mul (by positivity : (0:ℝ)≤H+6),
        ENNReal.ofReal_sum_of_nonneg (fun i _ => Real.rpow_nonneg (le_max_right _ _) _)] at hu
    _ = _ := by
      have hic (i : Fin n) : Measurable (fun x : Fin n → ℝ => f (x i)) := mF.comp (measurable_pi_apply i)
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ (fun i _ => hic i)]
      simp_rw [he]
      simp [f]

end CriticalSliced.Ranks

namespace CriticalSliced
open MeasureTheory Set
open scoped NNReal ENNReal
open OMA.S_arxiv_2610_12740

noncomputable def directionMoment {d : ℕ} (p : ℝ) (μ : ProbabilityMeasure (Point d)) (θ : Direction d) : ℝ≥0∞ :=
  ∫⁻ x, (ENNReal.ofReal |project θ x|) ^ (2*p) ∂(μ : Measure (Point d))

lemma measurable_directionMoment {d : ℕ} (p : ℝ) (μ : ProbabilityMeasure (Point d)) :
    Measurable (directionMoment p μ) := by
  have h : Measurable (fun z : Direction d × Point d =>
      (ENNReal.ofReal |project z.1 z.2|) ^ (2*p)) := by
    unfold project
    fun_prop
  exact h.lintegral_prod_right'

/-- Dimension-free averaging of the scalar square-root moment scale, under exactly
the moment budget in the original minimax experiment. -/
theorem projection_scale_average {d : ℕ} (p : ℝ) (μ ν : ProbabilityMeasure (Point d))
    {b : ℝ} (hμ : criticalMoment p μ ≤ ENNReal.ofReal b) (hν : criticalMoment p ν ≤ ENNReal.ofReal b) :
    (∫⁻ θ, (directionMoment p μ θ + directionMoment p ν θ) ^ (1/2 : ℝ) ∂directionLaw d) ≤
      2 * ENNReal.ofReal b := by
  have hhalf : (0 : ℝ) ≤ 1/2 := by norm_num
  have hh1 : (1/2:ℝ) ≤ 1 := by norm_num
  calc
    _ ≤ ∫⁻ θ, (directionMoment p μ θ) ^ (1/2:ℝ) +
          (directionMoment p ν θ) ^ (1/2:ℝ) ∂directionLaw d := by
      apply lintegral_mono
      intro θ
      exact ENNReal.rpow_add_le_add_rpow _ _ hhalf hh1
    _ = criticalMoment p μ + criticalMoment p ν := by
      exact lintegral_add_left ((measurable_directionMoment p μ).pow_const _) _
    _ ≤ _ := by simpa only [two_mul] using add_le_add hμ hν

/-- Any measurable projected risk bounded by a common scalar rate times its
projected scale integrates to the same rate, with constant independent of d. -/
theorem projection_risk_average {d : ℕ} (p : ℝ) (μ ν : ProbabilityMeasure (Point d))
    {b : ℝ} (hμ : criticalMoment p μ ≤ ENNReal.ofReal b) (hν : criticalMoment p ν ≤ ENNReal.ofReal b)
    (rateBound : ℝ≥0∞) (risk : Direction d → ℝ≥0∞)
    (h : ∀ᵐ θ ∂directionLaw d, risk θ ≤ rateBound *
      (directionMoment p μ θ + directionMoment p ν θ) ^ (1/2:ℝ)) :
    (∫⁻ θ, risk θ ∂directionLaw d) ≤ rateBound * (2*ENNReal.ofReal b) := by
  have hm := ((measurable_directionMoment p μ).add (measurable_directionMoment p ν)).pow_const (1/2:ℝ)
  calc
    _ ≤ _ := lintegral_mono_ae h
    _ = _ := lintegral_const_mul rateBound hm
    _ ≤ _ := mul_le_mul_of_nonneg_left (projection_scale_average p μ ν hμ hν) zero_le

end CriticalSliced

namespace CriticalSliced.PoissonBlock
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- Tail bound for the actual subsample count used in the fixed-sample experiment. -/
theorem poisson_overflow (k : ℝ≥0) (N : ℕ) :
    (poissonMeasure k).real {m : ℕ | N < m} ≤ Real.exp ((k:ℝ)-(N:ℝ)*Real.log 2) := by
  let μ := poissonMeasure k
  have hi : Integrable (fun m : ℕ => (2:ℝ)^m) μ :=
    Integrable.of_integral_ne_zero ((integral_power k 2).trans_ne (Real.exp_pos _).ne')
  have hmono : {m : ℕ | N < m} ⊆ {m : ℕ | (2:ℝ)^N ≤ (2:ℝ)^m} :=
    fun _ hm => pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (Nat.le_of_lt hm)
  have hprob : μ.real {m : ℕ | N < m} ≤ μ.real {m : ℕ | (2:ℝ)^N ≤ (2:ℝ)^m} :=
    measureReal_mono hmono
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (f := fun m : ℕ => (2:ℝ)^m) (ae_of_all _ (fun n => by positivity)) hi ((2:ℝ)^N)
  have hmul := (mul_le_mul_of_nonneg_left hprob (show 0≤(2:ℝ)^N by positivity)).trans hmark
  change _ ≤ ∫ n : ℕ, (2:ℝ)^n ∂poissonMeasure k at hmul
  rw [integral_power] at hmul
  have hE : Real.exp ((k:ℝ)-(N:ℝ)*Real.log 2) = Real.exp k / (2:ℝ)^N := by
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2)]
  rw [hE, le_div_iff₀ (by positivity)]
  simpa [show (2:ℝ)-1=1 by norm_num, mul_comm,μ] using hmul

/-- For samples at least N long and independent Poisson counts of mean N/2,
each overflow event has exponentially small probability. -/
theorem poisson_half_overflow (N n : ℕ) (hN : N ≤ n) :
    (poissonMeasure ((N:ℝ≥0)/2)).real {m : ℕ | n < m} ≤
      Real.exp (-((Real.log 2-1/2)*(N:ℝ))) := by
  calc
    _ ≤ (poissonMeasure ((N:ℝ≥0)/2)).real {m : ℕ | N < m} :=
      measureReal_mono (fun _ h => lt_of_le_of_lt hN h)
    _ ≤ _ := by
      have h := poisson_overflow ((N:ℝ≥0)/2) N
      convert h using 2 <;> push_cast <;> ring

/-- Averaging the auxiliary subsample counts at each observation vector removes
the randomization without increasing absolute loss. -/
theorem derandomized_absolute_loss {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (μ : Measure Ω) (π : Measure A) [IsProbabilityMeasure π] (T : Ω → A → ℝ) (v : ℝ)
    (hT : ∀ᵐ z ∂μ, Integrable (T z) π) :
    (∫⁻ z, ENNReal.ofReal |(∫ a, T z a ∂π)-v| ∂μ) ≤
      ∫⁻ z, ∫⁻ a, ENNReal.ofReal |T z a-v| ∂π ∂μ := by
  apply lintegral_mono_ae
  filter_upwards [hT] with z hz
  have h : Integrable (fun a => T z a-v) π := hz.sub (integrable_const v)
  have hi : (∫ a, T z a-v ∂π)=(∫ a, T z a ∂π)-v := by
    rw [integral_sub hz (integrable_const v)]
    simp
  rw [← hi, ← ofReal_integral_eq_lintegral_ofReal h.abs (ae_of_all _ fun _ => abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := π) (fun a => T z a-v)

end CriticalSliced.PoissonBlock

namespace CriticalSliced
open MeasureTheory Set
open scoped ENNReal NNReal
open OMA.S_arxiv_2610_12740

private lemma absMoment_le_twice_root (ν : Measure ℝ) [IsProbabilityMeasure ν] (p : ℝ) :
    (∫⁻ t, (ENNReal.ofReal |t|)^p ∂ν) ≤ (∫⁻ t, (ENNReal.ofReal |t|)^(2*p) ∂ν) ^ (1/2:ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
    (f := fun t : ℝ => (ENNReal.ofReal |t|)^p) (g := fun _ : ℝ => (1:ℝ≥0∞))
    (by fun_prop) (by fun_prop)
  simpa only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ,
    ← ENNReal.rpow_mul, mul_comm p (2:ℝ)] using h

/-- Independent coupling bounds the one-dimensional powered transportation cost
using only the two critical moments. -/
theorem transportPower_moment_bound (p : ℝ) (hp : 1 ≤ p) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    transportPower p μ ν ≤ (2:ℝ≥0∞)^(p-1) *
      ((∫⁻ t, (ENNReal.ofReal |t|)^(2*p) ∂μ)^(1/2:ℝ) +
       (∫⁻ t, (ENNReal.ofReal |t|)^(2*p) ∂ν)^(1/2:ℝ)) := by
  let f (t : ℝ) := (ENNReal.ofReal |t|)^p
  have hm : Measurable f := by dsimp [f]; fun_prop
  let γ := μ.prod ν
  have marg : γ.fst = μ ∧ γ.snd = ν := ⟨Measure.fst_prod,Measure.snd_prod⟩
  have hr := (iInf_le (fun s : {γ : Measure (ℝ×ℝ) // γ.fst=μ ∧ γ.snd=ν} =>
    ∫⁻ z, (ENNReal.ofReal |z.1-z.2|)^p ∂s.val) ⟨γ,marg⟩)
  apply hr.trans
  have hx (a b : ℝ) : (ENNReal.ofReal |a-b|)^p ≤ (2:ℝ≥0∞)^(p-1)*(f a + f b) := by
    apply le_trans _ (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp)
    apply ENNReal.rpow_le_rpow _ (by linarith)
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (abs_sub _ _)
  have hfst : (∫⁻ z : ℝ×ℝ, f z.1 ∂γ) = ∫⁻ t, f t ∂μ := by
    rw [← lintegral_map hm measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd : (∫⁻ z : ℝ×ℝ, f z.2 ∂γ) = ∫⁻ t, f t ∂ν := by
    rw [← lintegral_map hm measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
  calc
    _ ≤ ∫⁻ z : ℝ×ℝ, (2:ℝ≥0∞)^(p-1)*(f z.1+f z.2) ∂γ := lintegral_mono (fun z => hx z.1 z.2)
    _ = (2:ℝ≥0∞)^(p-1)*((∫⁻ t, f t ∂μ)+(∫⁻ t, f t ∂ν)) := by
      have mm : Measurable (fun z : ℝ×ℝ => f z.1+f z.2) := (hm.comp measurable_fst).add (hm.comp measurable_snd)
      rw [lintegral_const_mul _ mm,lintegral_add_left (f := fun z : ℝ×ℝ => f z.1) (hm.comp measurable_fst),hfst,hsnd]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (absMoment_le_twice_root μ p) (absMoment_le_twice_root ν p)) zero_le

/-- On the precise moment class in the original statement, the target is finite
and bounded uniformly in d. This controls the zero output on Poisson-count overflow. -/
theorem slicedPower_moment_bound {d : ℕ} (p : ℝ) (hp : 1 ≤ p) (μ ν : ProbabilityMeasure (Point d))
    {b : ℝ} (hμ : criticalMoment p μ ≤ ENNReal.ofReal b) (hν : criticalMoment p ν ≤ ENNReal.ofReal b) :
    slicedPower p μ ν ≤ (2:ℝ≥0∞)^p*ENNReal.ofReal b := by
  let m (ρ : ProbabilityMeasure (Point d)) (θ : Direction d) :=
    (∫⁻ x, (ENNReal.ofReal |project θ x|)^(2*p) ∂(ρ : Measure (Point d))) ^ (1/2:ℝ)
  have hm (ρ : ProbabilityMeasure (Point d)) : Measurable (m ρ) := by
    have h : Measurable (fun z : Direction d × Point d => (ENNReal.ofReal |project z.1 z.2|)^(2*p)) := by
      unfold project
      fun_prop
    exact h.lintegral_prod_right'.pow_const _
  have hpt (θ : Direction d) : transportPower p ((μ : Measure _).map (project θ)) ((ν : Measure _).map (project θ)) ≤
      (2:ℝ≥0∞)^(p-1)*(m μ θ + m ν θ) := by
    have hproj : Measurable (project θ) := (continuous_const.inner continuous_id).measurable
    letI := Measure.isProbabilityMeasure_map hproj.aemeasurable (μ := (μ : Measure _))
    letI := Measure.isProbabilityMeasure_map hproj.aemeasurable (μ := (ν : Measure _))
    have h := transportPower_moment_bound p hp ((μ : Measure _).map (project θ)) ((ν : Measure _).map (project θ))
    have hfm : Measurable (fun t : ℝ => (ENNReal.ofReal |t|)^(2*p)) := by fun_prop
    simpa only [m,lintegral_map hfm hproj] using h
  unfold slicedPower
  calc
    _ ≤ _ := lintegral_mono hpt
    _ = (2:ℝ≥0∞)^(p-1)*(criticalMoment p μ + criticalMoment p ν) := by
      have mm : Measurable (fun θ => m μ θ + m ν θ) := (hm μ).add (hm ν)
      rw [lintegral_const_mul _ mm,lintegral_add_left (hm μ)]
      rfl
    _ ≤ (2:ℝ≥0∞)^(p-1)*(2*ENNReal.ofReal b) := by gcongr; simpa [two_mul] using add_le_add hμ hν
    _ = _ := by
      have ht := ENNReal.rpow_add (x := (2:ℝ≥0∞)) (p-1) 1 (by norm_num) (by norm_num)
      rw [sub_add_cancel, ENNReal.rpow_one] at ht
      rw [← mul_assoc,← ht]

end CriticalSliced

namespace CriticalSliced.PoissonBlock
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- Both independent fixed-data subsample counts fit with exponentially high probability. -/
theorem two_count_overflow (N n m : ℕ) (hn : N ≤ n) (hm : N ≤ m) :
    let μ := poissonMeasure ((N:ℝ≥0)/2)
    (μ.prod μ) {c : ℕ×ℕ | n<c.1 ∨ m<c.2} ≤
      2*ENNReal.ofReal (Real.exp (-((Real.log 2-1/2)*(N:ℝ)))) := by
  intro μ
  let A := {u : ℕ | n<u}
  let B := {v : ℕ | m<v}
  have h (i : ℕ) (hi : N ≤ i) : μ {u : ℕ | i<u} ≤ ENNReal.ofReal (Real.exp (-((Real.log 2-1/2)*(N:ℝ)))) := by
    have hi' := ENNReal.ofReal_le_ofReal (poisson_half_overflow N i hi)
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using hi'
  have eqs : {c : ℕ×ℕ | n<c.1 ∨ m<c.2} = (A ×ˢ univ) ∪ (univ ×ˢ B) := by ext c; simp [A,B]
  rw [eqs,two_mul]
  apply (measure_union_le _ _).trans
  simpa only [Measure.prod_prod,measure_univ,mul_one,one_mul] using add_le_add (h n hn) (h m hm)

/-- Passing from two simulated Poisson counts to an ordinary deterministic
estimator for fixed sample sizes. The good-event risk may be any uniform cap. -/
theorem fixed_count_derandomization {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (n m N : ℕ) (hn : N ≤ n) (hm : N ≤ m) (T : Ω → ℕ×ℕ → ℝ) (v : ℝ) (B : ℝ≥0∞) :
    let μ := poissonMeasure ((N:ℝ≥0)/2)
    let π := μ.prod μ
    let G := {c : ℕ×ℕ | c.1 ≤ n ∧ c.2 ≤ m}
    (∫⁻ z, ∫⁻ c in G, ENNReal.ofReal |T z c-v| ∂π ∂ρ) ≤ B →
    (∫⁻ z, ENNReal.ofReal |(∫ c, G.indicator (T z) c ∂π)-v| ∂ρ) ≤
      B+ENNReal.ofReal |v| * (2*ENNReal.ofReal (Real.exp (-((Real.log 2-1/2)*(N:ℝ))))) := by
  intro μ π G hg
  have mG : MeasurableSet G := .of_discrete
  have fG : G.Finite := (Set.finite_Iic n).prod (Set.finite_Iic m)
  have hp : π Gᶜ ≤ 2*ENNReal.ofReal (Real.exp (-((Real.log 2-1/2)*(N:ℝ)))) := by
    have eqs : Gᶜ = {c : ℕ×ℕ | n<c.1 ∨ m<c.2} := by
      ext c
      change (¬(c.1 ≤ n ∧ c.2 ≤ m)) ↔ n<c.1 ∨ m<c.2
      omega
    rw [eqs]
    exact two_count_overflow N n m hn hm
  have hI (z : Ω) : Integrable (G.indicator (T z)) π :=
    (integrable_indicator_iff mG).mpr (IntegrableOn.of_finite fG)
  have cut (z : Ω) : (∫⁻ c, ENNReal.ofReal |G.indicator (T z) c-v| ∂π) =
      (∫⁻ c in G, ENNReal.ofReal |T z c-v| ∂π) + ENNReal.ofReal |v| * π Gᶜ := by
    rw [← lintegral_add_compl (fun c => ENNReal.ofReal |G.indicator (T z) c-v|) mG]
    congr 1
    · apply setLIntegral_congr_fun mG
      intro c hc
      simp only [indicator_of_mem hc]
    · calc
        _ = ∫⁻ _ in Gᶜ, ENNReal.ofReal |v| ∂π := by
          apply setLIntegral_congr_fun mG.compl
          intro c hc
          simp [indicator_of_notMem hc]
        _ = _ := by simp
  calc
    _ ≤ _ := derandomized_absolute_loss ρ π (fun z => G.indicator (T z)) v (ae_of_all _ hI)
    _ = _ := by
      simp_rw [cut]
      rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
    _ ≤ _ := add_le_add hg (mul_le_mul_of_nonneg_left hp zero_le)

end CriticalSliced.PoissonBlock

namespace CriticalSliced
open MeasureTheory ProbabilityTheory Set
open OMA.S_arxiv_2610_12740
open scoped NNReal ENNReal
open PoissonBlock

/-- De-Poissonization for the original minimax risk. A common measurable
family of estimators with good-count risk R gives the stated fixed-sample
bound, including an explicit dimension-free overflow term. -/
theorem minimax_fixed_count_reduction {d n m : ℕ} {p b : ℝ} (hp : 1≤p)
    (T : Sample d n m → ℕ×ℕ → ℝ) (hT : ∀ c, Measurable (fun z => T z c)) (R : ℝ≥0∞) :
    let N := min n m
    let μ₀ := poissonMeasure ((N:ℝ≥0)/2)
    let π := μ₀.prod μ₀
    let G := {c : ℕ×ℕ | c.1 ≤ n ∧ c.2 ≤ m}
    (∀ μ ν : ProbabilityMeasure (Point d), criticalMoment p μ≤ENNReal.ofReal b →
      criticalMoment p ν≤ENNReal.ofReal b →
      (∫⁻ z, ∫⁻ c in G, ENNReal.ofReal |T z c-(slicedPower p μ ν).toReal| ∂π ∂sampleLaw n m μ ν) ≤ R) →
    minimaxRisk d n m p b ≤ R+(2:ℝ≥0∞)^p*ENNReal.ofReal b*
      (2*ENNReal.ofReal (Real.exp (-((Real.log 2-1/2)*(N:ℝ))))) := by
  intro N μ₀ π G hr
  let S (z : Sample d n m) := ∫ c, G.indicator (T z) c ∂π
  have hmS : Measurable S := by
    have h : Measurable (fun q : Sample d n m × (ℕ×ℕ) => G.indicator (T q.1) q.2) := by
      apply measurable_from_prod_countable_left
      intro c
      by_cases hc : c∈G
      · simpa only [indicator_of_mem hc] using hT c
      · simp only [indicator_of_notMem hc]; exact measurable_const
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  unfold OMA.S_arxiv_2610_12740.minimaxRisk
  apply (iInf_le _ ⟨S,hmS⟩).trans
  apply iSup_le
  intro μ
  apply iSup_le
  intro ν
  let P := sampleLaw n m μ.val ν.val
  haveI : IsProbabilityMeasure P := by unfold P sampleLaw; infer_instance
  have ht := slicedPower_moment_bound p hp μ.val ν.val μ.property ν.property
  have hta : ENNReal.ofReal |(slicedPower p μ.val ν.val).toReal| ≤ (2:ℝ≥0∞)^p*ENNReal.ofReal b := by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le.trans ht
  apply (fixed_count_derandomization P n m N (min_le_left _ _) (min_le_right _ _) T
    (slicedPower p μ.val ν.val).toReal R (hr μ.val ν.val μ.property ν.property)).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hta zero_le)

end CriticalSliced

namespace CriticalSliced.Sampling
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

/-- A binomial thinning of a Poisson sample count has exactly the scaled
Poisson law, allowing zero intensity and either endpoint probability. -/
theorem poisson_binomial_thinning (k : ℝ≥0) (p : unitInterval) :
    Measure.sum (fun n : ℕ => (poissonMeasure k {n}) • binomial n p) =
      poissonMeasure (k*(p:ℝ).toNNReal) := by
  let a : ℝ≥0 := k*(p:ℝ).toNNReal
  let b : ℝ≥0 := k*(1-(p:ℝ)).toNNReal
  have ha : (a:ℝ)=(k:ℝ)*(p:ℝ) := by simp [a,Real.toNNReal_of_nonneg p.property.1]
  have hb : (b:ℝ)=(k:ℝ)*(1-(p:ℝ)) := by simp [b,Real.toNNReal_of_nonneg (sub_nonneg.mpr p.property.2)]
  have hab : (k:ℝ)=(a:ℝ)+b := by rw [ha,hb]; ring
  apply Measure.ext_of_singleton
  intro j
  let w (n : ℕ) := (poissonMeasure k).real {n} * (binomial n p).real {j}
  have wz (n : ℕ) (hn : n<j) : w n=0 := by simp [w,binomial_real_singleton,Nat.choose_eq_zero_of_lt hn]
  have shift (m : ℕ) : w (m+j) = (poissonMeasure a).real {j} * (poissonMeasure b).real {m} := by
    dsimp [w]
    simp only [poissonMeasure_real_singleton,binomial_real_singleton,Nat.add_sub_cancel]
    rw [Nat.cast_choose ℝ (show j ≤ m+j by omega),Nat.add_sub_cancel]
    have e : Real.exp (-(k:ℝ))=Real.exp (-(a:ℝ))*Real.exp (-(b:ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      linarith
    rw [e,ha,hb,pow_add,mul_pow,mul_pow]
    have fj : (j.factorial:ℝ)≠0 := by positivity
    have fm : (m.factorial:ℝ)≠0 := by positivity
    have fnn : ((m+j).factorial:ℝ)≠0 := by positivity
    field_simp
  have sum : HasSum w ((poissonMeasure a).real {j}) := by
    rw [← hasSum_nat_add_iff' j]
    rw [Finset.sum_eq_zero (fun r hr => wz r (mem_range.mp hr)),sub_zero]
    simp_rw [shift]
    have base : HasSum (fun m : ℕ => (poissonMeasure b).real {m}) 1 := by
      simpa only [poissonMeasure_real_singleton] using hasSum_one_poissonMeasure b
    simpa using base.mul_left ((poissonMeasure a).real {j})
  change (Measure.sum (fun n : ℕ => (poissonMeasure k {n}) • binomial n p)) {j} = poissonMeasure a {j}
  rw [Measure.sum_apply _ (measurableSet_singleton _)]
  simp only [Measure.smul_apply,smul_eq_mul]
  calc
    _ = ∑' n : ℕ, ENNReal.ofReal (w n) := by
      apply tsum_congr
      intro n
      simp [w,measureReal_def]
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg measureReal_nonneg measureReal_nonneg) sum.summable,sum.tsum_eq]
      simp [measureReal_def]

end CriticalSliced.Sampling

namespace CriticalSliced.Sampling
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

private noncomputable def eventProb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (U : Set Ω) : unitInterval :=
  ⟨μ.real U, measureReal_nonneg, by simpa using (measureReal_mono (μ := μ) (Set.subset_univ U))⟩

noncomputable def successIndices {Ω : Type*} {n : ℕ} (U : Set Ω) (x : Fin n → Ω) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => x i∈U)

private theorem pattern_eq {Ω : Type*} {n : ℕ} (U : Set Ω) (s : Finset (Fin n)) :
    {x : Fin n → Ω | successIndices U x=s} = Set.univ.pi (fun i => if i∈s then U else Uᶜ) := by
  classical
  ext x
  change successIndices U x=s ↔ ∀ i ∈ (Set.univ : Set (Fin n)), x i ∈ if i∈s then U else Uᶜ
  simp only [Set.mem_univ,forall_true_left]
  constructor
  · intro h i
    have hi : x i∈U ↔ i∈s := by rw [← h]; simp [successIndices]
    by_cases hs : i∈s <;> simp [hs,hi]
  · intro h
    ext i
    have hi := h i
    by_cases hs : i∈s <;> simpa [hs,successIndices] using hi

private lemma pattern_measurable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {U : Set Ω} (hU : MeasurableSet U) (s : Finset (Fin n)) :
    MeasurableSet {x : Fin n → Ω | successIndices U x=s} := by
  classical
  rw [pattern_eq]
  apply MeasurableSet.pi (Set.to_countable _)
  intro i _
  split_ifs <;> first | exact hU | exact hU.compl

lemma measurable_successCount {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {U : Set Ω} (hU : MeasurableSet U) :
    Measurable (fun x : Fin n → Ω => (successIndices U x).card) := by
  have m : Measurable (fun x : Fin n → Ω => successIndices U x) :=
    measurable_to_countable' fun s => pattern_measurable hU s
  exact (measurable_of_countable (fun s : Finset (Fin n) => s.card)).comp m

private theorem iid_pattern {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (U : Set Ω) (s : Finset (Fin n)) :
    Measure.pi (fun _ : Fin n => μ) {x | successIndices U x=s} = μ U ^ s.card * μ Uᶜ ^ (n-s.card) := by
  classical
  rw [pattern_eq,Measure.pi_pi]
  have hi (i : Fin n) : μ (if i∈s then U else Uᶜ) = if i∈s then μ U else μ Uᶜ := by split_ifs <;> rfl
  simp_rw [hi]
  rw [Finset.prod_ite]
  have e : Finset.univ.filter (fun i : Fin n => i∉s)=sᶜ := by ext i; simp
  simp [e,Finset.card_compl]

/-- Under the actual product sampling law the count in any measurable event
has the binomial distribution, with the exact endpoint masses. -/
theorem iid_successCount_law {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) {U : Set Ω} (hU : MeasurableSet U) :
    (Measure.pi (fun _ : Fin n => μ)).map (fun x => (successIndices U x).card) =
       binomial n (eventProb μ U) := by
  classical
  let P := Measure.pi fun _ : Fin n => μ
  let p : unitInterval := (eventProb μ U)
  change P.map (fun x => (successIndices U x).card)=binomial n p
  apply Measure.ext_of_singleton
  intro j
  rw [Measure.map_apply (measurable_successCount hU) (measurableSet_singleton _)]
  let S := (Finset.univ : Finset (Fin n)).powersetCard j
  let E (s : Finset (Fin n)) := {x : Fin n → Ω | successIndices U x=s}
  have ev : (fun x : Fin n→Ω => (successIndices U x).card) ⁻¹' {j} = ⋃ s ∈ S, E s := by
    ext x
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_iUnion,exists_prop,E,Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨_,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,h⟩,rfl⟩,
      fun ⟨s,hs,e⟩ => e ▸ (Finset.mem_powersetCard.mp hs).2⟩
  have hd : Set.PairwiseDisjoint (↑S) E := by
    intro s _ t _ hst
    exact Set.disjoint_left.mpr fun _ hs ht => hst (hs.symm.trans ht)
  have weight (s : Finset (Fin n)) (hs : s∈S) : P (E s) = μ U^j * μ Uᶜ^(n-j) := by
    rw [← (Finset.mem_powersetCard.mp hs).2]
    exact iid_pattern μ U s
  rw [ev,measure_biUnion_finset hd (fun s _ => pattern_measurable hU s),
    Finset.sum_congr rfl weight,Finset.sum_const,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin,binomial_singleton]
  have hc : μ Uᶜ=ENNReal.ofReal (1-(p:ℝ)) := by
    change μ Uᶜ=ENNReal.ofReal (1-μ.real U)
    rw [← probReal_compl_eq_one_sub hU]
    simp [measureReal_def]
  have hu : μ U=ENNReal.ofReal (p:ℝ) := by simp [p,eventProb,measureReal_def]
  simp only [hc,hu,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_mul (pow_nonneg p.property.1 j),
    ENNReal.ofReal_pow p.property.1, ENNReal.ofReal_pow (sub_nonneg.mpr p.property.2),ENNReal.ofReal_natCast,mul_assoc]

/-- Poissonizing the actual i.i.d. experiment gives the law used in the
pointwise hinge estimates for each threshold. -/
theorem poissonized_successCount_law {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (k : ℝ≥0) {U : Set Ω} (hU : MeasurableSet U) :
    Measure.sum (fun n : ℕ => (poissonMeasure k {n}) •
      (Measure.pi (fun _ : Fin n => μ)).map (fun x => (successIndices U x).card)) =
      poissonMeasure (k * (μ U).toNNReal) := by
  simp_rw [iid_successCount_law μ _ hU]
  simpa only [eventProb,measureReal_def,ENNReal.toNNReal_toReal_eq] using
    poisson_binomial_thinning k (eventProb μ U)

end CriticalSliced.Sampling

namespace CriticalSliced.Sampling
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- A Poisson-sized i.i.d. sample, retaining its count and all observations. -/
abbrev RandomSample (Ω : Type*) := Σ n : ℕ, Fin n → Ω

private lemma measurable_sampleMk {Ω : Type*} [MeasurableSpace Ω] (n : ℕ) :
    Measurable (@Sigma.mk ℕ (fun m : ℕ => Fin m → Ω) n) :=
  measurable_iff_le_map.mpr (iInf_le _ n)

noncomputable def poissonSample {Ω : Type*} [MeasurableSpace Ω] (k : ℝ≥0) (μ : Measure Ω) :
    Measure (RandomSample Ω) :=
  Measure.sum fun n : ℕ => (poissonMeasure k {n}) •
    (Measure.pi fun _ : Fin n => μ).map (Sigma.mk n)

instance poissonSample_probability {Ω : Type*} [MeasurableSpace Ω] (k : ℝ≥0)
    (μ : Measure Ω) [IsProbabilityMeasure μ] : IsProbabilityMeasure (poissonSample k μ) := by
  constructor
  rw [poissonSample,Measure.sum_apply _ MeasurableSet.univ]
  have h (n : ℕ) : ((Measure.pi fun _ : Fin n => μ).map (@Sigma.mk ℕ (fun m : ℕ => Fin m → Ω) n)) univ=1 := by
    rw [Measure.map_apply (measurable_sampleMk n) MeasurableSet.univ,preimage_univ,measure_univ]
  simp only [Measure.smul_apply,smul_eq_mul,h,mul_one]
  simpa using (lintegral_countable' (μ := poissonMeasure k) (fun _ : ℕ => (1:ℝ≥0∞))).symm

noncomputable def sampleCount {Ω : Type*} (U : Set Ω) (z : RandomSample Ω) : ℕ :=
  (successIndices U z.2).card

lemma measurable_sampleCount {Ω : Type*} [MeasurableSpace Ω] {U : Set Ω} (hU : MeasurableSet U) :
    Measurable (sampleCount U) := by
  intro s hs
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  exact (measurable_successCount (n := n) hU) hs

/-- Count law on a common sample space that is independent of the threshold. -/
theorem sampleCount_law {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (k : ℝ≥0) {U : Set Ω} (hU : MeasurableSet U) :
    (poissonSample k μ).map (sampleCount U) = poissonMeasure (k*(μ U).toNNReal) := by
  rw [poissonSample,Measure.map_sum (measurable_sampleCount hU).aemeasurable]
  simpa only [Measure.map_smul,Measure.map_map (measurable_sampleCount hU) (measurable_sampleMk _),
    Function.comp_def,sampleCount] using poissonized_successCount_law μ k hU

/-- The estimator evaluated at two empirical threshold counts has exactly the
expectation used in the established scalar bias bound. -/
theorem empirical_hinge_mean {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (μ : Measure Ω) (ν : Measure Λ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (k : ℝ≥0) (K η : ℝ) {U : Set Ω} {V : Set Λ} (hU : MeasurableSet U) (hV : MeasurableSet V) :
    (∫ z : RandomSample Ω × RandomSample Λ, PoissonBlock.positivePartEstimate k K η
        (sampleCount U z.1) (sampleCount V z.2) ∂(poissonSample k μ).prod (poissonSample k ν)) =
    ∫ z : ℕ×ℕ, PoissonBlock.positivePartEstimate k K η z.1 z.2
      ∂(poissonMeasure (k*(μ U).toNNReal)).prod (poissonMeasure (k*(ν V).toNNReal)) := by
  rw [← sampleCount_law μ k hU,← sampleCount_law ν k hV,Measure.map_prod_map _ _ (measurable_sampleCount hU) (measurable_sampleCount hV)]
  rw [integral_map ((measurable_sampleCount hU).prodMap (measurable_sampleCount hV)).aemeasurable
    (measurable_of_countable (fun z : ℕ×ℕ => PoissonBlock.positivePartEstimate k K η z.1 z.2)).aestronglyMeasurable]
  rfl

end CriticalSliced.Sampling

namespace CriticalSliced.Sampling
open MeasureTheory ProbabilityTheory Set Finset
open scoped NNReal ENNReal

private noncomputable def obsValue (i : ℕ) (z : RandomSample ℝ) : ℝ :=
  if h : i<z.1 then z.2 ⟨i,h⟩ else 0

private lemma measurable_obsValue (i : ℕ) : Measurable (obsValue i) := by
  intro s hs
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  by_cases h : i<n
  · exact (show Measurable (fun x : Fin n→ℝ => obsValue i ⟨n,x⟩) by
      simpa only [obsValue,dif_pos h] using measurable_pi_apply (⟨i,h⟩ : Fin n)) hs
  · exact (show Measurable (fun x : Fin n→ℝ => obsValue i ⟨n,x⟩) by
      simp only [obsValue,dif_neg h]; exact measurable_const) hs

private lemma measurable_sampleSize : Measurable (fun z : RandomSample ℝ => z.1) := by
  intro s hs
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  exact (measurable_const : Measurable (fun _ : Fin n→ℝ => n)) hs

/-- Joint measurability of the strict empirical tail count in both the random
finite data and the continuous threshold. -/
theorem measurable_thresholdCount :
    Measurable (fun z : RandomSample ℝ × ℝ => sampleCount (Ioi z.2) z.1) := by
  classical
  let f (z : RandomSample ℝ × ℝ) (n : ℕ) := ∑ i ∈ range n, if z.2<obsValue i z.1 then (1:ℕ) else 0
  have h (n : ℕ) : Measurable (fun z => f z n) := by
    apply Finset.measurable_sum
    intro i _
    exact Measurable.ite (measurableSet_lt measurable_snd ((measurable_obsValue i).comp measurable_fst)) measurable_const measurable_const
  have mf : Measurable (fun z : (RandomSample ℝ × ℝ) × ℕ => f z.1 z.2) := measurable_from_prod_countable_left h
  have eq (z : RandomSample ℝ × ℝ) : sampleCount (Ioi z.2) z.1=f z z.1.1 := by
    rcases z with ⟨⟨n,x⟩,t⟩
    dsimp only [f]
    rw [← Fin.sum_univ_eq_sum_range]
    simp [successIndices,sampleCount,obsValue,Finset.sum_boole]
  simpa only [eq,Function.comp_def,id_eq] using mf.comp (measurable_id.prodMk (measurable_sampleSize.comp measurable_fst))

/-- Layer cake for the actual empirical count, with a deterministic finite
tuple of arbitrary size including the empty sample. -/
theorem empirical_tail_layer (z : RandomSample ℝ) {p : ℝ} (hp : 0<p) :
    (∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (y^(p-1))*(sampleCount (Ioi y) z : ℝ≥0∞)) =
      (∑ i : Fin z.1, ENNReal.ofReal ((max (z.2 i) 0)^p)) / ENNReal.ofReal p := by
  classical
  let X (i : Fin z.1) := max (z.2 i) 0
  have hX : AEMeasurable X Measure.count := (measurable_of_countable _).aemeasurable
  have hX0 : 0≤ᵐ[Measure.count] X := ae_of_all _ (fun i => le_max_right _ _)
  have hcount (y : ℝ) (hy : y∈Ioi (0:ℝ)) :
      Measure.count {i | y<X i} = (sampleCount (Ioi y) z:ℝ≥0∞) := by
    have eq : {i | y<X i} = (successIndices (Ioi y) z.2 : Set (Fin z.1)) := by
      ext i
      simp [X,successIndices,lt_max_iff,not_lt.mpr (show 0<y from hy).le]
    rw [eq,Measure.count_apply_finset]
    rfl
  calc
    _ = ∫⁻ y in Ioi (0:ℝ), Measure.count {i | y<X i} * ENNReal.ofReal (y^(p-1)) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro y hy
      simp only [hcount y hy,mul_comm]
    _ = _ := by
      have he := lintegral_rpow_eq_lintegral_meas_lt_mul Measure.count hX0 hX hp
      rw [lintegral_count,tsum_fintype] at he
      change _ = (∑ i : Fin z.1, ENNReal.ofReal (X i ^ p)) / ENNReal.ofReal p
      rw [he,mul_comm,ENNReal.mul_div_cancel_right (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top]

/-- One signed half-plane contribution for the powered transport estimator. -/
noncomputable def halfEstimator (p k K η : ℝ) (z : RandomSample ℝ × RandomSample ℝ) : ℝ :=
  ∫ y in Ioi (0:ℝ), ∫ x, if x∈Ioc (-y) y then (y-x)^(p-2)*
    PoissonBlock.positivePartEstimate k K η (sampleCount (Ioi x) z.1) (sampleCount (Ioi y) z.2) else 0

theorem measurable_halfEstimator (p k K η : ℝ) : Measurable (halfEstimator p k K η) := by
  let S := RandomSample ℝ × RandomSample ℝ
  let T := (S × ℝ) × ℝ
  have mx : Measurable (fun t : T => sampleCount (Ioi t.2) t.1.1.1) :=
    measurable_thresholdCount.comp (((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk measurable_snd)
  have my : Measurable (fun t : T => sampleCount (Ioi t.1.2) t.1.1.2) :=
    measurable_thresholdCount.comp (((measurable_snd.comp measurable_fst).comp measurable_fst).prodMk (measurable_snd.comp measurable_fst))
  have mh : Measurable (fun t : T => PoissonBlock.positivePartEstimate k K η
    (sampleCount (Ioi t.2) t.1.1.1) (sampleCount (Ioi t.1.2) t.1.1.2)) :=
    (measurable_of_countable (fun v : ℕ×ℕ => PoissonBlock.positivePartEstimate k K η v.1 v.2)).comp (mx.prodMk my)
  have ms : MeasurableSet {t : T | t.2∈Ioc (-t.1.2) t.1.2} :=
    (measurableSet_lt (measurable_snd.comp measurable_fst).neg measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst))
  have h : Measurable (fun t : T => if t.2∈Ioc (-t.1.2) t.1.2 then (t.1.2-t.2)^(p-2)*
      PoissonBlock.positivePartEstimate k K η (sampleCount (Ioi t.2) t.1.1.1) (sampleCount (Ioi t.1.2) t.1.1.2) else 0) :=
    Measurable.ite ms ((((measurable_snd.comp measurable_fst).sub measurable_snd).pow_const _).mul mh) measurable_const
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume)).integral_prod_right' (ν := volume.restrict (Ioi 0)) |>.measurable

end CriticalSliced.Sampling

namespace CriticalSliced.Sampling
open MeasureTheory Set
open scoped NNReal ENNReal

private lemma abs_integral_lintegral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω→ℝ) :
    ENNReal.ofReal |∫ x, f x ∂μ| ≤ ∫⁻ x, ENNReal.ofReal |f x| ∂μ := by
  simpa only [← ofReal_norm,Real.norm_eq_abs] using enorm_integral_le_lintegral_enorm (μ := μ) f

/-- A signed triangular integral is bounded by the weighted radial integral
of any pointwise envelope, with the exact geometric constant. -/
theorem signed_triangle_bound {p : ℝ} (hp : 1<p) (f : ℝ → ℝ → ℝ) (E : ℝ → ℝ≥0∞)
    (h : ∀ (y : ℝ), 0<y → ∀ x∈Ioc (-y) y, ENNReal.ofReal |f x y| ≤ E y) :
    ENNReal.ofReal |∫ y in Ioi (0:ℝ), ∫ x in Ioc (-y) y, (y-x)^(p-2)*f x y| ≤
      ENNReal.ofReal (2^(p-1)/(p-1)) * ∫⁻ y in Ioi 0, ENNReal.ofReal (y^(p-1))*E y := by
  apply (abs_integral_lintegral _ _).trans
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Ioi
  intro y hy
  apply (abs_integral_lintegral _ _).trans
  calc
    _ ≤ ∫⁻ x in Ioc (-y) y, ENNReal.ofReal ((y-x)^(p-2))*E y := by
      apply setLIntegral_mono' measurableSet_Ioc
      intro x hx
      have hw := Real.rpow_nonneg (sub_nonneg.mpr hx.2) (p-2)
      simp only [abs_mul,abs_of_nonneg hw,ENNReal.ofReal_mul hw]
      exact mul_le_mul_of_nonneg_left (h y hy x hx) zero_le
    _ = _ := by rw [lintegral_mul_const _ (by fun_prop),PoissonBlock.triangular_weight hp hy,mul_assoc]

lemma halfEstimator_eq_setIntegral (p k K η : ℝ) (z : RandomSample ℝ×RandomSample ℝ) :
    halfEstimator p k K η z = ∫ y in Ioi (0:ℝ), ∫ x in Ioc (-y) y,
      (y-x)^(p-2)*PoissonBlock.positivePartEstimate k K η
        (sampleCount (Ioi x) z.1) (sampleCount (Ioi y) z.2) := by
  unfold halfEstimator
  apply integral_congr_ae
  filter_upwards with y
  rw [← integral_indicator (μ := volume) (f := fun x : ℝ => (y-x)^(p-2)*PoissonBlock.positivePartEstimate k K η
    (sampleCount (Ioi x) z.1) (sampleCount (Ioi y) z.2)) (measurableSet_Ioc (a := -y) (b := y))]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x∈Ioc (-y) y <;> simp [hx]

/-- The absolute value of the actual signed transport estimate on every
finite sample is dominated by the sum of pth powers of outer observations. -/
theorem halfEstimator_envelope {p k K η : ℝ} (hp : 1<p) (hk : 0<k) (hK : 0<K) (hη : 0<η)
    (z : RandomSample ℝ × RandomSample ℝ) :
    let D := (4*(1+(2+Real.exp (η*K/2))/Real.pi)/k)*(1+K)
    ENNReal.ofReal |halfEstimator p k K η z| ≤ ENNReal.ofReal (2^(p-1)/(p-1)) *
      (ENNReal.ofReal D * ((∑ i : Fin z.2.1, ENNReal.ofReal ((max (z.2.2 i) 0)^p))/ENNReal.ofReal p)) := by
  intro D
  let c := 4*(1+(2+Real.exp (η*K/2))/Real.pi)/k
  have c0 : 0≤c := by dsimp [c]; positivity
  have hD : 0≤D := mul_nonneg c0 (by linarith)
  have pair (A B : ℕ) : ENNReal.ofReal |PoissonBlock.positivePartEstimate k K η A B| ≤
      ENNReal.ofReal D * (B:ℝ≥0∞) := by
    have hb := PoissonBlock.positivePart_outer_envelope A B hk hK hη
    change |PoissonBlock.positivePartEstimate k K η A B| ≤ c*(if B≠0 ∧ _ then (B:ℝ)+K else 0) at hb
    rw [← ENNReal.ofReal_natCast B,← ENNReal.ofReal_mul hD]
    apply ENNReal.ofReal_le_ofReal
    apply hb.trans
    change _ ≤ c*(1+K)*(B:ℝ)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ c0
    split_ifs with active
    · have hB : (1:ℝ)≤B := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr active.1)
      nlinarith only [mul_nonneg (show 0≤(B:ℝ)-1 by linarith) hK.le]
    · positivity
  rw [halfEstimator_eq_setIntegral]
  apply (signed_triangle_bound hp _ (fun y => ENNReal.ofReal D*(sampleCount (Ioi y) z.2 : ℝ≥0∞))
    (fun _ _ _ _ => pair _ _)).trans
  apply mul_le_mul_of_nonneg_left _ zero_le
  rw [← empirical_tail_layer z.2 (by linarith : 0<p),← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact le_of_eq (lintegral_congr fun y => by ac_rfl)

end CriticalSliced.Sampling

namespace CriticalSliced.Sampling
open MeasureTheory Set
open scoped NNReal ENNReal

private lemma pos_moment_le (ν : Measure ℝ) {p : ℝ} (hp : 0≤p) :
    (∫⁻ v, ENNReal.ofReal ((max v 0)^(2*p)) ∂ν) ≤ ∫⁻ v, (ENNReal.ofReal |v|)^(2*p) ∂ν := by
  apply lintegral_mono
  intro x
  dsimp only
  rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity : 0≤2*p)]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (le_max_right _ _)
    (max_le (le_abs_self _) (abs_nonneg _)) (by positivity))

noncomputable def thresholdBias (μ ν : Measure ℝ) (k : ℝ≥0) (K η x y : ℝ) : ℝ :=
  |(∫ z : RandomSample ℝ × RandomSample ℝ, PoissonBlock.positivePartEstimate k K η
      (sampleCount (Ioi x) z.1) (sampleCount (Ioi y) z.2) ∂(poissonSample k μ).prod (poissonSample k ν)) -
    max (ν.real (Ioi y)-μ.real (Ioi x)) 0|

lemma thresholdBias_eq (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (k : ℝ≥0) (hk : 0<k) (K η x y : ℝ) :
    thresholdBias μ ν k K η x y =
      PoissonBlock.hingeBias k K η (k*(μ (Ioi x)).toNNReal) (k*(ν (Ioi y)).toNNReal) := by
  unfold thresholdBias PoissonBlock.hingeBias
  rw [empirical_hinge_mean μ ν k K η measurableSet_Ioi measurableSet_Ioi]
  have he : ((↑(k*(ν (Ioi y)).toNNReal):ℝ) - (↑(k*(μ (Ioi x)).toNNReal):ℝ))/(k:ℝ) =
      ν.real (Ioi y)-μ.real (Ioi x) := by
    simp only [NNReal.coe_mul,ENNReal.coe_toNNReal_eq_toReal,measureReal_def]
    rw [← mul_sub,mul_div_cancel_left₀ _ (show (k:ℝ)≠0 from (show (0:ℝ)<k from hk).ne')]
  rw [he]

/-- Integrated absolute local bias on the entire upper transport triangle,
now expressed directly under the Poisson-sized i.i.d. sampling experiment
and using strict empirical tails from the same sample at all thresholds. -/
theorem empirical_triangular_bias (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p J K η : ℝ} (k : ℝ≥0) (hp : 1<p) (hJ : 0<J) (hk : (1:ℝ)≤k)
    (hK : 1≤K) (hη : 0<η) (hη1 : η≤1)
    (hmom : (∫⁻ v, (ENNReal.ofReal |v|)^(2*p) ∂ν) ≤ ENNReal.ofReal (J^2)) :
    (∫⁻ y in Ioi 0, ∫⁻ x in Ioc (-y) y, ENNReal.ofReal ((y-x)^(p-2)) *
        ENNReal.ofReal (thresholdBias μ ν k K η x y)) ≤
    ENNReal.ofReal (2^(p-1)/(p-1)) * ENNReal.ofReal ((128/Real.sqrt η)*J*
      ((1+Real.sqrt (Real.log k))/Real.sqrt ((k:ℝ)*K) + 2*(K*Real.exp (2*η*K))/Real.sqrt k)) := by
  let X (v : ℝ) := max v 0
  have hX : AEMeasurable X ν := (measurable_id.max measurable_const).aemeasurable
  have hX0 : 0≤ᵐ[ν] X := ae_of_all _ fun _ => le_max_right _ _
  have h := PoissonBlock.hingeBias_triangular ν hX hX0 (fun x _ => k*(μ (Ioi x)).toNNReal)
      hp hJ hk hK hη hη1 ((pos_moment_le ν (by linarith : 0≤p)).trans hmom)
  apply le_trans _ h
  apply le_of_eq
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have ht : {v : ℝ | y<X v}=Ioi y := by
    ext v
    simp [X,not_lt.mpr (show 0<y from hy).le]
  simp only [ht,Real.toNNReal_coe,thresholdBias_eq μ ν k (show 0<k by exact_mod_cast (show (0:ℝ)<k by linarith))]

end CriticalSliced.Sampling

namespace CriticalSliced.Sampling
open MeasureTheory ProbabilityTheory Set Finset
open scoped NNReal ENNReal

/-- Uncentered second moment of the Poisson sample size is finite, also at zero. -/
lemma poisson_count_square_lt_top (k : ℝ≥0) :
    (∫⁻ n : ℕ, ENNReal.ofReal ((n:ℝ)^2) ∂poissonMeasure k) < ⊤ := by
  let μ := poissonMeasure k
  have point (n : ℕ) : ENNReal.ofReal ((n:ℝ)^2) ≤
      2 * ENNReal.ofReal (((n:ℝ)-k)^2) + ENNReal.ofReal (2*(k:ℝ)^2) := by
    have h : (n:ℝ)^2 ≤ 2*((n:ℝ)-k)^2+2*(k:ℝ)^2 := by nlinarith only [sq_nonneg ((n:ℝ)-2*k)]
    simpa (disch := positivity) only [ENNReal.ofReal_add,ENNReal.ofReal_mul,ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal h
  calc
    _ ≤ ∫⁻ n : ℕ, 2*ENNReal.ofReal (((n:ℝ)-k)^2)+ENNReal.ofReal (2*(k:ℝ)^2) ∂μ := lintegral_mono point
    _ = 2*ENNReal.ofReal k+ENNReal.ofReal (2*(k:ℝ)^2) := by
      rw [lintegral_add_right _ measurable_const,lintegral_const_mul' _ _ (by norm_num),lintegral_const,measure_univ,mul_one,
        PoissonBlock.poisson_centered_second]
    _ < _ := by finiteness

noncomputable def sampleSum {Ω : Type*} (g : Ω→ℝ) (z : RandomSample Ω) : ℝ := ∑ i, g (z.2 i)

lemma measurable_sampleSum {Ω : Type*} [MeasurableSpace Ω] {g : Ω→ℝ} (hg : Measurable g) :
    Measurable (sampleSum g) := by
  intro s hs
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  exact (show Measurable (fun x : Fin n→Ω => ∑ i, g (x i)) from
    Finset.measurable_sum _ (fun i _ => hg.comp (measurable_pi_apply i))) hs

/-- A Poisson sum of square-integrable marks has finite second moment.
The bound here only uses the empirical Cauchy-Schwarz inequality. -/
theorem poissonSample_sum_square {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (k : ℝ≥0) (g : Ω→ℝ) (hg : Measurable g) :
    (∫⁻ z, ENNReal.ofReal ((sampleSum g z)^2) ∂poissonSample k μ) ≤
      (∫⁻ m : ℕ, ENNReal.ofReal ((m:ℝ)^2) ∂poissonMeasure k) * ∫⁻ x, ENNReal.ofReal ((g x)^2) ∂μ := by
  let M := ∫⁻ x, ENNReal.ofReal ((g x)^2) ∂μ
  let h (z : RandomSample Ω) := ENNReal.ofReal ((sampleSum g z)^2)
  have mh : Measurable h := by dsimp only [h]; exact ENNReal.measurable_ofReal.comp ((measurable_sampleSum hg).pow_const _)
  have mf : Measurable (fun x => ENNReal.ofReal ((g x)^2)) := ENNReal.measurable_ofReal.comp (hg.pow_const _)
  have single (n : ℕ) (i : Fin n) : (∫⁻ x : Fin n → Ω, ENNReal.ofReal ((g (x i))^2) ∂Measure.pi (fun _ => μ)) = M :=
    (measurePreserving_eval (fun _ : Fin n => μ) i).lintegral_comp mf
  have per (n : ℕ) : (∫⁻ x : Fin n→Ω, h ⟨n,x⟩ ∂Measure.pi (fun _ => μ)) ≤ ENNReal.ofReal ((n:ℝ)^2)*M := by
    calc
      _ ≤ ∫⁻ x : Fin n→Ω, (n:ℝ≥0∞)*∑ i, ENNReal.ofReal ((g (x i))^2) ∂Measure.pi (fun _ => μ) := by
        apply lintegral_mono
        intro x
        have hs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := fun i => g (x i))
        have e := ENNReal.ofReal_le_ofReal hs
        simpa only [h,sampleSum,card_univ,Fintype.card_fin,ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast,ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg (g (x i)))] using e
      _ = _ := by
        rw [lintegral_const_mul' _ _ (by finiteness), lintegral_finsetSum (f := fun i (x : Fin n → Ω) => ENNReal.ofReal ((g (x i))^2)) univ (fun i _ => mf.comp (measurable_pi_apply i))]
        simp_rw [single]
        simp [ENNReal.ofReal_pow (Nat.cast_nonneg n),pow_two,mul_assoc]
  change (∫⁻ z, h z ∂_) ≤ _ * M
  rw [poissonSample,lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, smul_eq_mul, lintegral_map mh (measurable_sampleMk _)]
  calc
    _ ≤ ∑' n : ℕ, poissonMeasure k {n} * (ENNReal.ofReal ((n:ℝ)^2)*M) :=
      ENNReal.tsum_le_tsum fun n => mul_le_mul_of_nonneg_left (per n) zero_le
    _ = _ := by
      rw [lintegral_countable',← ENNReal.tsum_mul_right]
      apply tsum_congr
      intro i
      ac_rfl

end CriticalSliced.Sampling

namespace CriticalSliced.Sampling
open MeasureTheory ProbabilityTheory Set Finset
open scoped NNReal ENNReal

/-- Square integrability of the implemented signed transport estimator
on the critical moment class. No moment assumption on the inner law is needed. -/
theorem halfEstimator_memLp_two (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p K η : ℝ} (k : ℝ≥0) (hp : 1<p) (hk : 0<k) (hK : 0<K) (hη : 0<η)
    (hm : (∫⁻ x, (ENNReal.ofReal |x|)^(2*p) ∂ν) < ⊤) :
    MemLp (halfEstimator p k K η) 2 ((poissonSample k μ).prod (poissonSample k ν)) := by
  let g (x : ℝ) := (max x 0)^p
  have mg : Measurable g := by dsimp [g]; fun_prop
  have g0 (t : ℝ) : 0 ≤ g t := Real.rpow_nonneg (le_max_right _ _) _
  have s0 (z : RandomSample ℝ) : 0 ≤ sampleSum g z := Finset.sum_nonneg fun i _ => g0 _
  have gs (t : ℝ) : g t^2 = (max t 0)^(2*p) := by
    calc
      _ = ((max t 0)^p)^(2:ℝ) := by simp [g]
      _ = _ := by rw [← Real.rpow_mul (le_max_right _ _),mul_comm]
  have gm : (∫⁻ t, ENNReal.ofReal ((g t)^2) ∂ν)<⊤ := by
    simp_rw [gs]
    exact (pos_moment_le ν (by linarith : 0 ≤ p)).trans_lt hm
  let D := (4*(1+(2+Real.exp (η*K/2))/Real.pi)/(k:ℝ))*(1+K)
  let C := ENNReal.ofReal (2^(p-1)/(p-1))*ENNReal.ofReal D/(ENNReal.ofReal p)
  have cp : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by linarith)
  have ctop : C < ⊤ := by dsimp [C]; rw [div_eq_mul_inv]; exact ENNReal.mul_lt_top (by finiteness) (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr cp))
  let P := (poissonSample k μ).prod (poissonSample k ν)
  let T := halfEstimator p k K η
  have mt : Measurable T := measurable_halfEstimator _ _ _ _
  have point (z : RandomSample ℝ × RandomSample ℝ) : ENNReal.ofReal |T z| ≤ C*ENNReal.ofReal (sampleSum g z.2) := by
    apply (halfEstimator_envelope hp (show (0:ℝ)<k from hk) hK hη z).trans_eq
    simp only [C,D,sampleSum, ENNReal.ofReal_sum_of_nonneg (fun i _ => g0 (z.2.2 i)),g,div_eq_mul_inv]
    ac_rfl
  have p2 (z : RandomSample ℝ × RandomSample ℝ) : ENNReal.ofReal ((T z)^2) ≤ C^2*ENNReal.ofReal ((sampleSum g z.2)^2) := by
    have q := pow_le_pow_left' (point z) 2
    simpa only [mul_pow,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs,← ENNReal.ofReal_pow (s0 _)] using q
  have ms : Measurable (fun z : RandomSample ℝ => ENNReal.ofReal ((sampleSum g z)^2)) :=
    ENNReal.measurable_ofReal.comp ((measurable_sampleSum mg).pow_const _)
  have snd : (∫⁻ z : RandomSample ℝ × RandomSample ℝ, ENNReal.ofReal ((sampleSum g z.2)^2) ∂P) =
      ∫⁻ z, ENNReal.ofReal ((sampleSum g z)^2) ∂poissonSample k ν :=
    measurePreserving_snd.lintegral_comp ms
  apply (memLp_two_iff_integrable_sq mt.aestronglyMeasurable).mpr
  refine ⟨(mt.pow_const _).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  change (∫⁻ z, ‖T z^2‖ₑ ∂P)<⊤
  simp only [Real.enorm_of_nonneg (sq_nonneg _)]
  apply (lintegral_mono p2).trans_lt
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ctop.ne),snd]
  exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ctop) ((poissonSample_sum_square ν k g mg).trans_lt
    (ENNReal.mul_lt_top (poisson_count_square_lt_top k) gm))

end CriticalSliced.Sampling

namespace CriticalSliced.Sampling
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

theorem lintegral_poissonSample {Ω : Type*} [MeasurableSpace Ω] (k : ℝ≥0) (μ : Measure Ω)
    (g : RandomSample Ω→ℝ≥0∞) (mg : Measurable g) :
    (∫⁻ z, g z ∂poissonSample k μ) = ∑' n : ℕ, poissonMeasure k {n} *
       ∫⁻ x : Fin n → Ω, g ⟨n,x⟩ ∂Measure.pi (fun _ => μ) := by
  rw [poissonSample,lintegral_sum_measure]
  simp_rw [lintegral_smul_measure,smul_eq_mul,lintegral_map mg (measurable_sampleMk _)]

private lemma poisson_mass_shift (k : ℝ≥0) (n : ℕ) :
    poissonMeasure k {n+1} * ((n:ℝ≥0∞)+1) = (k:ℝ≥0∞)*poissonMeasure k {n} := by
  have h : (poissonMeasure k).real {n+1} * ((n:ℝ)+1) = (k:ℝ)*(poissonMeasure k).real {n} := by
    simp only [poissonMeasure_real_singleton,pow_succ,Nat.factorial_succ,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
    field_simp <;> ring
  have v := congrArg ENNReal.ofReal h
  rw [ENNReal.ofReal_mul (show 0 ≤ (poissonMeasure k).real {n+1} from measureReal_nonneg)] at v
  simpa only [ENNReal.ofReal_mul (show 0≤(k:ℝ) from k.property),
    measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one,
    ENNReal.ofReal_one,ENNReal.ofReal_natCast,ENNReal.ofReal_coe_nnreal] using v

noncomputable def deletionSum {Ω : Type*} (F : Ω × RandomSample Ω → ℝ≥0∞) : RandomSample Ω → ℝ≥0∞
  | ⟨0,_⟩ => 0
  | ⟨n+1,x⟩ => ∑ i : Fin (n+1), F (x i, ⟨n,fun j => x (i.succAbove j)⟩)

private lemma measurable_deletionTerm {Ω : Type*} [MeasurableSpace Ω] {F : Ω×RandomSample Ω → ℝ≥0∞}
    (hF : Measurable F) {n : ℕ} (i : Fin (n+1)) :
    Measurable (fun x : Fin (n+1)→Ω => F (x i,⟨n,fun j => x (i.succAbove j)⟩)) :=
  hF.comp ((measurable_pi_apply i).prodMk ((measurable_sampleMk n).comp
    (measurable_pi_lambda _ (fun j => measurable_pi_apply (i.succAbove j)))))

lemma measurable_deletionSum {Ω : Type*} [MeasurableSpace Ω] {F : Ω×RandomSample Ω → ℝ≥0∞}
    (hF : Measurable F) : Measurable (deletionSum F) := by
  intro s hs
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  cases n with
  | zero => exact (measurable_const : Measurable (fun _ : Fin 0 → Ω => (0:ℝ≥0∞))) hs
  | succ n => exact (Finset.measurable_sum _ (fun i _ => measurable_deletionTerm (n:=n) hF i)) hs

/-- Deleting one marked observation and summing over every possible deletion
is exactly equivalent in expectation to adding one independent mark. This is
the Mecke identity for the Poisson-sized ordered i.i.d. sample. -/
theorem poisson_sample_mecke {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (k : ℝ≥0) (F : Ω×RandomSample Ω→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, deletionSum F z ∂poissonSample k μ) =
       (k:ℝ≥0∞)*∫⁻ z, ∫⁻ a, F (a,z) ∂μ ∂poissonSample k μ := by
  let g (n : ℕ) := ∫⁻ x : Fin n→Ω, ∫⁻ a, F (a,⟨n,x⟩) ∂μ ∂Measure.pi (fun _ => μ)
  have hsingle (n : ℕ) (i : Fin (n+1)) :
      (∫⁻ x : Fin (n+1) → Ω, F (x i,⟨n,fun j => x (i.succAbove j)⟩) ∂Measure.pi (fun _ => μ)) = g n := by
    let f (z : Ω×(Fin n→Ω)) := F (z.1, ⟨n,z.2⟩)
    have mf : Measurable f := hF.comp (measurable_fst.prodMk ((measurable_sampleMk n).comp measurable_snd))
    exact ((measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) i).lintegral_comp mf).trans (lintegral_prod_symm f mf.aemeasurable)
  have hs (n : ℕ) : (∫⁻ x : Fin (n+1)→Ω, deletionSum F ⟨n+1,x⟩ ∂Measure.pi (fun _ => μ)) = ((n:ℝ≥0∞)+1)*g n := by
    simp only [deletionSum,lintegral_finsetSum _ (fun i _ => measurable_deletionTerm hF i),hsingle]
    simp
  rw [lintegral_poissonSample k μ _ (measurable_deletionSum hF),lintegral_poissonSample k μ _ hF.lintegral_prod_left']
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [deletionSum,lintegral_zero,mul_zero,zero_add]
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  change poissonMeasure k {n+1}*(∫⁻ x : Fin (n+1)→Ω, deletionSum F ⟨n+1,x⟩ ∂Measure.pi (fun _ => μ)) =
      (k:ℝ≥0∞)*(poissonMeasure k {n}*g n)
  rw [hs,← mul_assoc,poisson_mass_shift,mul_assoc]

end CriticalSliced.Sampling

namespace CriticalSliced.Sampling
open MeasureTheory ProbabilityTheory Finset Set
open scoped NNReal ENNReal

/-- First moment formula for a sum of nonnegative marks, without integrability assumptions. -/
theorem poissonSample_sum_lintegral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (k : ℝ≥0) (g : Ω → ℝ≥0∞) (mg : Measurable g) :
    (∫⁻ z, ∑ i : Fin z.1, g (z.2 i) ∂poissonSample k μ) = (k:ℝ≥0∞)*∫⁻ a, g a ∂μ := by
  have h := poisson_sample_mecke μ k (fun z => g z.1) (mg.comp measurable_fst)
  have eq (z : RandomSample Ω) : deletionSum (fun a : Ω × RandomSample Ω => g a.1) z = ∑ i, g (z.2 i) := by
    rcases z with ⟨n,x⟩
    cases n <;> simp [deletionSum]
  simpa only [eq,lintegral_const,measure_univ,mul_one] using h

/-- The triangular weight on the product of the positive radial half-line and the real line.
Coordinates are ordered (outer threshold, inner threshold). -/
noncomputable def triangleKernel (p : ℝ) (q : ℝ×ℝ) : ℝ :=
  if q.2∈Ioc (-q.1) q.1 then (q.1-q.2)^(p-2) else 0

lemma measurable_triangleKernel (p : ℝ) : Measurable (triangleKernel p) := by
  exact Measurable.ite ((measurableSet_lt measurable_fst.neg measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst)) ((measurable_fst.sub measurable_snd).pow_const _) measurable_const

lemma triangleKernel_nonneg (p : ℝ) (q : ℝ×ℝ) : 0 ≤ triangleKernel p q := by
  unfold triangleKernel
  split_ifs with h
  · exact Real.rpow_nonneg (sub_nonneg.mpr h.2) _
  · exact le_rfl

noncomputable def halfPlane : Measure (ℝ×ℝ) := (volume.restrict (Ioi (0:ℝ))).prod volume

instance halfPlane_sfinite : SFinite halfPlane := by unfold halfPlane; infer_instance

private lemma triangle_slice (p y : ℝ) (E : ℝ → ℝ≥0∞) :
    (∫⁻ x, ENNReal.ofReal (triangleKernel p (y,x))*E x) =
      ∫⁻ x in Ioc (-y) y, ENNReal.ofReal ((y-x)^(p-2))*E x := by
  rw [← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr
  intro x
  by_cases h : x∈Ioc (-y) y <;> simp [triangleKernel,h]

/-- Exact reduction of a positive (possibly infinite) radial envelope to one dimension. -/
theorem triangle_radial_envelope {p : ℝ} (hp : 1<p) (E : ℝ→ℝ≥0∞) (mE : Measurable E) :
    (∫⁻ q, ENNReal.ofReal (triangleKernel p q)*E q.1 ∂halfPlane) =
    ENNReal.ofReal (2^(p-1)/(p-1))*∫⁻ y in Ioi 0, ENNReal.ofReal (y^(p-1))*E y := by
  rw [halfPlane,lintegral_prod (fun q : ℝ×ℝ => ENNReal.ofReal (triangleKernel p q)*E q.1) ((ENNReal.measurable_ofReal.comp (measurable_triangleKernel p)).mul (mE.comp measurable_fst)).aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro y hy
  dsimp only
  rw [triangle_slice p y (fun _ => E y),lintegral_mul_const _ (by fun_prop),PoissonBlock.triangular_weight hp hy,mul_assoc]

/-- The common-sample integrand whose half-plane integral defines the empirical estimator. -/
noncomputable def halfKernel (p k K η : ℝ) (z : RandomSample ℝ × RandomSample ℝ) (q : ℝ × ℝ) : ℝ :=
  triangleKernel p q * PoissonBlock.positivePartEstimate k K η
    (sampleCount (Ioi q.2) z.1) (sampleCount (Ioi q.1) z.2)

lemma measurable_halfKernel (p k K η : ℝ) :
    Measurable (fun t : (RandomSample ℝ × RandomSample ℝ) × (ℝ × ℝ) => halfKernel p k K η t.1 t.2) := by
  let T := (RandomSample ℝ × RandomSample ℝ) × (ℝ × ℝ)
  have mx : Measurable (fun t : T => sampleCount (Ioi t.2.2) t.1.1) := measurable_thresholdCount.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  have my : Measurable (fun t : T => sampleCount (Ioi t.2.1) t.1.2) := measurable_thresholdCount.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  exact ((measurable_triangleKernel p).comp measurable_snd).mul
    ((measurable_of_countable (fun v : ℕ×ℕ => PoissonBlock.positivePartEstimate k K η v.1 v.2)).comp (mx.prodMk my))

private lemma positivePart_count_dom (A B : ℕ) {k K η : ℝ} (hk : 0<k) (hK : 0<K) (hη : 0<η) :
    ENNReal.ofReal |PoissonBlock.positivePartEstimate k K η A B| ≤
    ENNReal.ofReal ((4*(1+(2+Real.exp (η*K/2))/Real.pi)/k)*(1+K)) * (B:ℝ≥0∞) := by
  let c := 4*(1+(2+Real.exp (η*K/2))/Real.pi)/k
  have c0 : 0≤c := by dsimp [c]; positivity
  have hb := PoissonBlock.positivePart_outer_envelope A B hk hK hη
  change |PoissonBlock.positivePartEstimate k K η A B| ≤ c*(if B≠0 ∧ _ then (B:ℝ)+K else 0) at hb
  rw [← ENNReal.ofReal_natCast B,← ENNReal.ofReal_mul (show 0≤c*(1+K) from mul_nonneg c0 (by linarith))]
  apply ENNReal.ofReal_le_ofReal
  apply hb.trans
  change _ ≤ c*(1+K)*(B:ℝ)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ c0
  split_ifs with active
  · have hB : (1:ℝ)≤B := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr active.1)
    nlinarith only [mul_nonneg (show 0≤(B:ℝ)-1 by linarith) hK.le]
  · positivity

/-- Absolute-integral envelope before cancellation. This gives pathwise Fubini for arbitrary finite data. -/
theorem halfKernel_norm_bound {p k K η : ℝ} (hp : 1<p) (hk : 0<k) (hK : 0<K) (hη : 0<η)
    (z : RandomSample ℝ × RandomSample ℝ) :
    let D := (4*(1+(2+Real.exp (η*K/2))/Real.pi)/k)*(1+K)
    (∫⁻ q, ‖halfKernel p k K η z q‖ₑ ∂halfPlane) ≤
    ENNReal.ofReal D*(ENNReal.ofReal (2^(p-1)/(p-1))*
       ((∑ i : Fin z.2.1, ENNReal.ofReal ((max (z.2.2 i) 0)^p))/ENNReal.ofReal p)) := by
  intro D
  let E (y : ℝ) := (sampleCount (Ioi y) z.2 : ℝ≥0∞)
  have mE : Measurable E :=
    (measurable_of_countable (fun v : ℕ => (v:ℝ≥0∞))).comp (measurable_thresholdCount.comp (measurable_const.prodMk measurable_id))
  calc
    _ ≤ ∫⁻ q, ENNReal.ofReal D*(ENNReal.ofReal (triangleKernel p q)*E q.1) ∂halfPlane := by
      apply lintegral_mono
      intro q
      dsimp only
      rw [halfKernel,← ofReal_norm,Real.norm_eq_abs,abs_mul,abs_of_nonneg (triangleKernel_nonneg p q),
        ENNReal.ofReal_mul (triangleKernel_nonneg p q),mul_left_comm]
      exact mul_le_mul_of_nonneg_left (positivePart_count_dom _ _ hk hK hη) zero_le
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,triangle_radial_envelope hp E mE,← empirical_tail_layer z.2 (by linarith : 0<p)]

theorem integrable_halfKernel {p k K η : ℝ} (hp : 1<p) (hk : 0<k) (hK : 0<K) (hη : 0<η)
    (z : RandomSample ℝ × RandomSample ℝ) : Integrable (halfKernel p k K η z) halfPlane := by
  refine ⟨((measurable_halfKernel p k K η).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  apply (halfKernel_norm_bound hp hk hK hη z).trans_lt
  rw [div_eq_mul_inv]
  apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
  apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
  apply ENNReal.mul_lt_top (ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top))
  exact ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (by linarith))

theorem halfEstimator_eq_integral_kernel {p k K η : ℝ} (hp : 1<p) (hk : 0<k) (hK : 0<K) (hη : 0<η)
    (z : RandomSample ℝ × RandomSample ℝ) :
    halfEstimator p k K η z = ∫ q, halfKernel p k K η z q ∂halfPlane := by
  rw [halfPlane,integral_prod _ (integrable_halfKernel hp hk hK hη z)]
  apply integral_congr_ae
  filter_upwards with y
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x∈Ioc (-y) y <;> simp [halfKernel,triangleKernel,hx]

end CriticalSliced.Sampling

namespace CriticalSliced.Sampling
open MeasureTheory ProbabilityTheory Set Finset
open scoped NNReal ENNReal

private lemma finite_pos_moment (ν : Measure ℝ) [IsProbabilityMeasure ν] {p : ℝ} (hp : 0≤p)
    (hm : (∫⁻ t, (ENNReal.ofReal |t|)^(2*p) ∂ν)<⊤) :
    (∫⁻ t, ENNReal.ofReal ((max t 0)^p) ∂ν)<⊤ := by
  have cr := (pos_moment_le ν hp).trans_lt hm
  have bound (t : ℝ) : ENNReal.ofReal ((max t 0)^p) ≤ 1+ENNReal.ofReal ((max t 0)^(2*p)) := by
    have ge := Real.rpow_nonneg (le_max_right t 0) p
    have eq : (max t 0)^(2*p) = ((max t 0)^p)^2 := by
      rw [mul_comm,Real.rpow_mul (le_max_right _ _),Real.rpow_two]
    rw [eq,← ENNReal.ofReal_one,← ENNReal.ofReal_add (by norm_num) (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith only [sq_nonneg ((max t 0)^p - 1/2)])
  apply (lintegral_mono bound).trans_lt
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
  exact ENNReal.add_lt_top.mpr ⟨by norm_num,cr⟩

/-- The transport integrand is absolutely integrable on the joint space of
both Poisson clouds and both thresholds. -/
theorem joint_halfKernel_integrable (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p K η : ℝ} (k : ℝ≥0) (hp : 1<p) (hk : 0<k) (hK : 0<K) (hη : 0<η)
    (hm : (∫⁻ t, (ENNReal.ofReal |t|)^(2*p) ∂ν)<⊤) :
    Integrable (fun w : (RandomSample ℝ×RandomSample ℝ)×(ℝ×ℝ) => halfKernel p k K η w.1 w.2)
      (((poissonSample k μ).prod (poissonSample k ν)).prod halfPlane) := by
  let P := (poissonSample k μ).prod (poissonSample k ν)
  let g (t : ℝ) := ENNReal.ofReal ((max t 0)^p)
  have mg : Measurable g := by dsimp [g]; fun_prop
  let M (z : RandomSample ℝ) := ∑ i : Fin z.1, g (z.2 i)
  have mM : Measurable M := by
    intro s hs
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro n
    exact (show Measurable (fun x : Fin n→ℝ => ∑ i, g (x i)) from
      Finset.measurable_sum _ (fun i _ => mg.comp (measurable_pi_apply i))) hs
  let c := ENNReal.ofReal ((4*(1+(2+Real.exp (η*K/2))/Real.pi)/(k:ℝ))*(1+K))*
      ENNReal.ofReal (2^(p-1)/(p-1))*(ENNReal.ofReal p)⁻¹
  have hc : c<⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (by linarith)))
  have major (z : RandomSample ℝ×RandomSample ℝ) :
      (∫⁻ q, ‖halfKernel p k K η z q‖ₑ ∂halfPlane) ≤ c*M z.2 := by
    apply (halfKernel_norm_bound hp (show 0<(k:ℝ) from hk) hK hη z).trans_eq
    simp only [c,M,g,div_eq_mul_inv]
    ac_rfl
  refine ⟨(measurable_halfKernel p k K η).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm,lintegral_prod _ (measurable_halfKernel p k K η).enorm.aemeasurable]
  apply (lintegral_mono major).trans_lt
  rw [lintegral_const_mul' _ _ hc.ne]
  have snd : (∫⁻ z : RandomSample ℝ×RandomSample ℝ, M z.2 ∂P) = ∫⁻ z, M z ∂poissonSample k ν :=
    measurePreserving_snd.lintegral_comp mM
  rw [snd]
  apply ENNReal.mul_lt_top hc
  change (∫⁻ z, ∑ i : Fin z.1, g (z.2 i) ∂poissonSample k ν)<⊤
  rw [poissonSample_sum_lintegral ν k g mg]
  exact ENNReal.mul_lt_top (by finiteness) (finite_pos_moment ν (by linarith) hm)

/-- Fubini identifies the expectation of the single measurable estimator
with the integral of its thresholdwise Poisson means. -/
theorem halfEstimator_mean (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p K η : ℝ} (k : ℝ≥0) (hp : 1<p) (hk : 0<k) (hK : 0<K) (hη : 0<η)
    (hm : (∫⁻ t, (ENNReal.ofReal |t|)^(2*p) ∂ν)<⊤) :
    let P := (poissonSample k μ).prod (poissonSample k ν)
    (∫ z, halfEstimator p k K η z ∂P) =
      ∫ q, triangleKernel p q * ∫ z, PoissonBlock.positivePartEstimate k K η
        (sampleCount (Ioi q.2) z.1) (sampleCount (Ioi q.1) z.2) ∂P ∂halfPlane := by
  intro P
  simp_rw [halfEstimator_eq_integral_kernel hp (show 0<(k:ℝ) from hk) hK hη]
  rw [integral_integral_swap (joint_halfKernel_integrable μ ν k hp hk hK hη hm)]
  apply integral_congr_ae
  filter_upwards with q
  exact integral_const_mul _ _

/-- The exact positive half-line layer cake for a general population law. -/
theorem population_tail_layer (ν : Measure ℝ) {p : ℝ} (hp : 0<p) :
    (∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (y^(p-1))*ν (Ioi y)) =
       (∫⁻ t, ENNReal.ofReal ((max t 0)^p) ∂ν)/ENNReal.ofReal p := by
  let X (t : ℝ) := max t 0
  have mX : AEMeasurable X ν := (measurable_id.max measurable_const).aemeasurable
  have he := lintegral_rpow_eq_lintegral_meas_lt_mul ν (ae_of_all _ (fun t => le_max_right t 0)) mX hp
  have cut (y : ℝ) (hy : y∈Ioi (0:ℝ)) : {t : ℝ | y<X t} = Ioi y := by
    ext t
    simp [X,not_lt.mpr (show 0<y from hy).le]
  calc
    _ = ∫⁻ y in Ioi (0:ℝ), ν {t | y<X t} * ENNReal.ofReal (y^(p-1)) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro y hy
      dsimp only
      rw [cut y hy,mul_comm]
    _ = _ := by
      change _ = (∫⁻ t, ENNReal.ofReal ((X t)^p) ∂ν)/ENNReal.ofReal p
      rw [he,mul_comm,ENNReal.mul_div_cancel_right (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top]

end CriticalSliced.Sampling

namespace CriticalSliced.Sampling
open MeasureTheory Set
open scoped NNReal ENNReal

private lemma measurable_tail (μ : Measure ℝ) : Measurable (fun t : ℝ => μ (Ioi t)) := by
  apply Antitone.measurable
  intro x y xy
  exact measure_mono (Ioi_subset_Ioi xy)

/-- Population counterpart of the triangular contribution to powered transport. -/
noncomputable def halfPopulation (p : ℝ) (μ ν : Measure ℝ) : ℝ :=
  ∫ q, triangleKernel p q * max (ν.real (Ioi q.1)-μ.real (Ioi q.2)) 0 ∂halfPlane

private lemma integrable_population_hinge (μ ν : Measure ℝ) [IsProbabilityMeasure ν] {p : ℝ} (hp : 1<p)
    (hm : (∫⁻ t, (ENNReal.ofReal |t|)^(2*p) ∂ν)<⊤) :
    Integrable (fun q : ℝ×ℝ => triangleKernel p q*max (ν.real (Ioi q.1)-μ.real (Ioi q.2)) 0) halfPlane := by
  have mh : Measurable (fun q : ℝ×ℝ => max (ν.real (Ioi q.1)-μ.real (Ioi q.2)) 0) :=
    (((measurable_tail ν).ennreal_toReal.comp measurable_fst).sub ((measurable_tail μ).ennreal_toReal.comp measurable_snd)).max measurable_const
  refine ⟨((measurable_triangleKernel p).mul mh).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have bd (q : ℝ×ℝ) : ‖triangleKernel p q*max (ν.real (Ioi q.1)-μ.real (Ioi q.2)) 0‖ₑ ≤
       ENNReal.ofReal (triangleKernel p q)*ν (Ioi q.1) := by
    rw [Real.enorm_of_nonneg (mul_nonneg (triangleKernel_nonneg _ _) (le_max_right _ _)),ENNReal.ofReal_mul (triangleKernel_nonneg _ _)]
    apply mul_le_mul_of_nonneg_left _ zero_le
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν (Ioi q.1))]
    exact ENNReal.ofReal_le_ofReal (max_le (sub_le_self _ measureReal_nonneg) measureReal_nonneg)
  apply (lintegral_mono bd).trans_lt
  rw [triangle_radial_envelope hp _ (measurable_tail ν),population_tail_layer ν (by linarith : 0<p),div_eq_mul_inv]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top (finite_pos_moment ν (by linarith) hm)
    (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (by linarith))))

/-- Critical-moment bias of the mean of the implemented transport estimator.
This is an absolute error between real Bochner integrals, under the joint sample law. -/
theorem halfEstimator_bias (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p J K η : ℝ} (k : ℝ≥0) (hp : 1<p) (hJ : 0<J) (hk : (1:ℝ)≤k)
    (hK : 1≤K) (hη : 0<η) (hη1 : η≤1)
    (hm : (∫⁻ t, (ENNReal.ofReal |t|)^(2*p) ∂ν)≤ENNReal.ofReal (J^2)) :
    let P := (poissonSample k μ).prod (poissonSample k ν)
    ENNReal.ofReal |(∫ z, halfEstimator p k K η z ∂P)-halfPopulation p μ ν| ≤
    ENNReal.ofReal (2^(p-1)/(p-1))*ENNReal.ofReal ((128/Real.sqrt η)*J*
      ((1+Real.sqrt (Real.log k))/Real.sqrt ((k:ℝ)*K) + 2*(K*Real.exp (2*η*K))/Real.sqrt k)) := by
  intro P
  have hk0 : 0<k := by exact_mod_cast (show (0:ℝ)<k by linarith)
  have hK0 : 0<K := by linarith
  have hmfin := hm.trans_lt ENNReal.ofReal_lt_top
  let m (q : ℝ×ℝ) := ∫ z, PoissonBlock.positivePartEstimate k K η
         (sampleCount (Ioi q.2) z.1) (sampleCount (Ioi q.1) z.2) ∂P
  let t (q : ℝ×ℝ) := max (ν.real (Ioi q.1)-μ.real (Ioi q.2)) 0
  have j := joint_halfKernel_integrable μ ν k hp hk0 hK0 hη hmfin
  have im : Integrable (fun q => triangleKernel p q*m q) halfPlane := by
    have same (q : ℝ×ℝ) : (∫ z, halfKernel p k K η z q ∂P) = triangleKernel p q*m q := integral_const_mul _ _
    exact j.integral_prod_right.congr (ae_of_all _ same)
  have it : Integrable (fun q => triangleKernel p q*t q) halfPlane := integrable_population_hinge μ ν hp hmfin
  rw [halfEstimator_mean μ ν k hp hk0 hK0 hη hmfin]
  change ENNReal.ofReal |(∫ q, triangleKernel p q*m q ∂halfPlane)-(∫ q, triangleKernel p q*t q ∂halfPlane)| ≤ _
  rw [← integral_sub im it]
  apply (abs_integral_lintegral _ _).trans
  apply le_trans _ (empirical_triangular_bias μ ν k hp hJ hk hK hη hη1 hm)
  have same (q : ℝ×ℝ) : ENNReal.ofReal |triangleKernel p q*m q-triangleKernel p q*t q| =
      ENNReal.ofReal (triangleKernel p q)*ENNReal.ofReal (thresholdBias μ ν k K η q.2 q.1) := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (triangleKernel_nonneg p q),ENNReal.ofReal_mul (triangleKernel_nonneg _ _)]
    rfl
  have mT : Measurable (fun q : ℝ×ℝ => thresholdBias μ ν k K η q.2 q.1) := by
    let H (w : (RandomSample ℝ×RandomSample ℝ)×(ℝ×ℝ)) := PoissonBlock.positivePartEstimate k K η
       (sampleCount (Ioi w.2.2) w.1.1) (sampleCount (Ioi w.2.1) w.1.2)
    have mx : Measurable (fun w : (RandomSample ℝ×RandomSample ℝ)×(ℝ×ℝ) => sampleCount (Ioi w.2.2) w.1.1) :=
      measurable_thresholdCount.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
    have my : Measurable (fun w : (RandomSample ℝ×RandomSample ℝ)×(ℝ×ℝ) => sampleCount (Ioi w.2.1) w.1.2) :=
      measurable_thresholdCount.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
    have mH : Measurable H := (measurable_of_countable (fun c : ℕ×ℕ => PoissonBlock.positivePartEstimate k K η c.1 c.2)).comp (mx.prodMk my)
    have mt : Measurable t := (((measurable_tail ν).ennreal_toReal.comp measurable_fst).sub
      ((measurable_tail μ).ennreal_toReal.comp measurable_snd)).max measurable_const
    exact ((mH.stronglyMeasurable.integral_prod_left' (μ := P)).measurable.sub mt).abs
  simp_rw [same]
  rw [halfPlane,lintegral_prod (fun q : ℝ×ℝ => ENNReal.ofReal (triangleKernel p q)*
    ENNReal.ofReal (thresholdBias μ ν k K η q.2 q.1))
    (((ENNReal.measurable_ofReal.comp (measurable_triangleKernel p)).mul (ENNReal.measurable_ofReal.comp mT)).aemeasurable)]
  apply le_of_eq
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro y _
  exact triangle_slice p y (fun x => ENNReal.ofReal (thresholdBias μ ν k K η x y))

end CriticalSliced.Sampling

namespace CriticalSliced.Sampling
open MeasureTheory ProbabilityTheory Set Finset
open scoped NNReal ENNReal

/-- Insert one observation into an arbitrary finite ordered data set. -/
def prependMark {Ω : Type*} (a : Ω) (z : RandomSample Ω) : RandomSample Ω :=
  ⟨z.1+1, Fin.cons a z.2⟩

private lemma sampleCount_sum {Ω : Type*} (U : Set Ω) (z : RandomSample Ω) [DecidablePred (·∈U)] :
    sampleCount U z = ∑ i, if z.2 i∈U then (1:ℕ) else 0 := by
  classical
  simp [sampleCount,successIndices,Finset.sum_boole]
  congr 1
  ext i
  simp

theorem sampleCount_prepend {Ω : Type*} (U : Set Ω) (a : Ω) (z : RandomSample Ω) [Decidable (a∈U)] :
    sampleCount U (prependMark a z) = if a∈U then sampleCount U z+1 else sampleCount U z := by
  classical
  simp only [sampleCount_sum,prependMark,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  split_ifs <;> omega

/-- Uniform local increment constant from the analytic positive-part estimator. -/
noncomputable def markIncrementConstant (k K η : ℝ) : ℝ :=
  let E := Real.exp (η*K/2)
  let U := (1+(2+E)/Real.pi)/k
  let L := 1/(2*k)+((4+η*K*E)/k+(1+E)/(k*Real.sqrt (η*K)))/Real.pi
  L+21*U+4*U*(1+K)

/-- Weighted area of the triangular region affected by a mark of height h. -/
theorem triangle_height_measure {p : ℝ} (hp : 1<p) (h : ℝ) :
    (∫⁻ q, ENNReal.ofReal (triangleKernel p q)*(if q.1<h then 1 else 0) ∂halfPlane) =
    ENNReal.ofReal (2^(p-1)/(p-1))*(ENNReal.ofReal ((max h 0)^p)/ENNReal.ofReal p) := by
  let E (y : ℝ) : ℝ≥0∞ := if y<h then 1 else 0
  have mE : Measurable E := Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const
  change (∫⁻ q, ENNReal.ofReal (triangleKernel p q)*E q.1 ∂halfPlane) = _
  rw [triangle_radial_envelope hp E mE]
  have point (y : ℝ) : E y = (Measure.dirac h) (Ioi y) := by
    by_cases hy : y<h <;> simp [E,Measure.dirac_apply' _ measurableSet_Ioi,hy]
  simp_rw [point]
  rw [population_tail_layer _ (by linarith : 0<p),lintegral_dirac h (fun t : ℝ => ENNReal.ofReal ((max t 0)^p))]

private noncomputable def localHinge (k K η : ℝ) (z : RandomSample ℝ×RandomSample ℝ) (q : ℝ×ℝ) : ℝ :=
  PoissonBlock.positivePartEstimate k K η (sampleCount (Ioi q.2) z.1) (sampleCount (Ioi q.1) z.2)

/-- Any mark change whose thresholdwise support is below h has an integrated
effect at most the local increment bound times the exact triangular area. -/
theorem halfEstimator_diff_height {p k K η h C : ℝ} (hp : 1<p) (hk : 0<k) (hK : 0<K) (hη : 0<η)
    (z w : RandomSample ℝ×RandomSample ℝ)
    (bd : ∀ q : ℝ×ℝ, |localHinge k K η z q-localHinge k K η w q|≤C)
    (supp : ∀ q : ℝ×ℝ, h≤q.1 → localHinge k K η z q=localHinge k K η w q) :
    ENNReal.ofReal |halfEstimator p k K η z-halfEstimator p k K η w| ≤
    ENNReal.ofReal C * (ENNReal.ofReal (2^(p-1)/(p-1))*(ENNReal.ofReal ((max h 0)^p)/ENNReal.ofReal p)) := by
  rw [halfEstimator_eq_integral_kernel hp hk hK hη z,halfEstimator_eq_integral_kernel hp hk hK hη w,
    ← integral_sub (integrable_halfKernel hp hk hK hη z) (integrable_halfKernel hp hk hK hη w)]
  apply (abs_integral_lintegral _ _).trans
  rw [← triangle_height_measure hp h,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro q
  change ENNReal.ofReal |triangleKernel p q*localHinge k K η z q-triangleKernel p q*localHinge k K η w q| ≤ _
  rw [← mul_sub,abs_mul,abs_of_nonneg (triangleKernel_nonneg p q),ENNReal.ofReal_mul (triangleKernel_nonneg _ _)]
  by_cases hy : q.1<h
  · simp only [if_pos hy,mul_one,mul_comm (ENNReal.ofReal C)]
    exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (bd q)) zero_le
  · simp only [if_neg hy,supp q (le_of_not_gt hy),sub_self,abs_zero,ENNReal.ofReal_zero,mul_zero,le_refl]

/-- For an outer observation of value a, the complete integrated add-one cost
is bounded pathwise by a constant times its positive pth power. -/
theorem outer_mark_diff {p k K η : ℝ} (hp : 1<p) (hk : 0<k) (hK : 1≤K) (hη : 0<η)
    (a : ℝ) (z w : RandomSample ℝ) :
    ENNReal.ofReal |halfEstimator p k K η (z,prependMark a w)-halfEstimator p k K η (z,w)| ≤
      ENNReal.ofReal (markIncrementConstant k K η)*
       (ENNReal.ofReal (2^(p-1)/(p-1))*(ENNReal.ofReal ((max a 0)^p)/ENNReal.ofReal p)) := by
  classical
  have ca (A B : ℕ) := (PoissonBlock.positivePartEstimate_add_one A B hk hK hη).2
  have c0 : 0 ≤ markIncrementConstant k K η := (abs_nonneg _).trans (ca 0 0)
  apply halfEstimator_diff_height hp hk (by linarith) hη
  · intro q
    simp only [localHinge,sampleCount_prepend]
    split_ifs
    · exact ca _ _
    · simpa only [sub_self,abs_zero] using c0
  · intro q hq
    simp only [localHinge,sampleCount_prepend,Set.mem_Ioi,if_neg (not_lt_of_ge hq)]

/-- An inner mark with at least r remaining inner points above each threshold
it affects is restricted to the outer rank-r cutoff. At ties the inequality
uses the actual strict threshold comparison. -/
theorem inner_mark_diff {n : ℕ} {p k K η : ℝ} (hp : 1<p) (hk : 0<k) (hK : 1≤K) (hη : 0<η)
    (z : RandomSample ℝ) (Y : Fin n→ℝ) (hY : Antitone Y) (a : ℝ) (r H : ℕ)
    (hr : ∀ x<a, r ≤ sampleCount (Ioi x) z) (hH : 6*(K+2)≤(H:ℝ)) :
    ENNReal.ofReal |halfEstimator p k K η (prependMark a z,⟨n,Y⟩)-halfEstimator p k K η (z,⟨n,Y⟩)| ≤
      ENNReal.ofReal (markIncrementConstant k K η)*
       (ENNReal.ofReal (2^(p-1)/(p-1))*(ENNReal.ofReal ((max (Ranks.rankHeight Y H r) 0)^p)/ENNReal.ofReal p)) := by
  classical
  have ca (A B : ℕ) := (PoissonBlock.positivePartEstimate_add_one A B hk hK hη).1
  have c0 : 0 ≤ markIncrementConstant k K η := (abs_nonneg _).trans (ca 0 0)
  apply halfEstimator_diff_height hp hk (by linarith) hη
  · intro q
    simp only [localHinge,sampleCount_prepend]
    split_ifs
    · exact ca _ _
    · simpa only [sub_self,abs_zero] using c0
  · intro q hq
    simp only [localHinge,sampleCount_prepend,Set.mem_Ioi]
    split_ifs with hx
    · by_contra ne
      exact (not_lt_of_ge hq) (Ranks.inner_increment_rank_support Y hY r H _ (hr _ hx) (by linarith) hH ne)
    · rfl

end CriticalSliced.Sampling

namespace CriticalSliced.Sampling
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

private lemma sq_expectation_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω→ℝ} (hf : MemLp f 2 μ) :
    (∫ x, f x ∂μ)^2 ≤ ∫ x, (f x)^2 ∂μ := by
  have h := variance_nonneg f μ
  rw [variance_eq_sub hf] at h
  exact sub_nonneg.mp h

private lemma sections_memLp_two
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : α×β→ℝ} (mF : Measurable F) (hF : MemLp F 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y => F (x,y)) 2 ν := by
  filter_upwards [hF.integrable_sq.prod_right_ae] with x hx
  exact (memLp_two_iff_integrable_sq (mF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hx

/-- Integrating out one independent sample is a contraction on the squared-moment scale. -/
theorem product_mean_memLp (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : α×β→ℝ} (mF : Measurable F) (hF : MemLp F 2 (μ.prod ν)) :
    MemLp (fun x => ∫ y, F (x,y) ∂ν) 2 μ := by
  have mg := mF.stronglyMeasurable.integral_prod_right' (ν := ν)
  apply (memLp_two_iff_integrable_sq mg.aestronglyMeasurable).mpr
  apply hF.integrable_sq.integral_prod_left.mono (mg.measurable.pow_const 2).aestronglyMeasurable
  filter_upwards [sections_memLp_two μ ν mF hF] with x hx
  change ‖(∫ y, F (x,y) ∂ν)^2‖ ≤ ‖∫ y, (F (x,y))^2 ∂ν‖
  rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (integral_nonneg (fun y => sq_nonneg (F (x,y))))]
  exact sq_expectation_le ν hx

theorem product_mean_square_le (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : α×β→ℝ} (mF : Measurable F) (hF : MemLp F 2 (μ.prod ν)) :
    (∫ x, (∫ y, F (x,y) ∂ν)^2 ∂μ) ≤ ∫ z, (F z)^2 ∂μ.prod ν := by
  rw [integral_prod (fun z => (F z)^2) hF.integrable_sq]
  apply integral_mono_ae (product_mean_memLp μ ν mF hF).integrable_sq hF.integrable_sq.integral_prod_left
  filter_upwards [sections_memLp_two μ ν mF hF] with x hx using sq_expectation_le ν hx

/-- The exact total-variance identity for independent outer and inner sampling.
All second moments and conditional means are taken under the displayed product measures. -/
theorem product_variance_decomposition (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : α×β→ℝ} (mF : Measurable F) (hF : MemLp F 2 (μ.prod ν)) :
    variance F (μ.prod ν) =
      (∫ x, variance (fun y => F (x,y)) ν ∂μ) + variance (fun x => ∫ y, F (x,y) ∂ν) μ := by
  let G (x : α) := ∫ y, F (x,y) ∂ν
  have hg := product_mean_memLp μ ν mF hF
  have eq : (fun x => variance (fun y => F (x,y)) ν) =ᵐ[μ]
      fun x => (∫ y, (F (x,y))^2 ∂ν) - (G x)^2 := by
    filter_upwards [sections_memLp_two μ ν mF hF] with x hx using variance_eq_sub hx
  have mean : (∫ z, F z ∂μ.prod ν) = ∫ x, G x ∂μ := integral_prod F (hF.integrable (by norm_num))
  have sq : (∫ z, (F z)^2 ∂μ.prod ν) = ∫ x, ∫ y, (F (x,y))^2 ∂ν ∂μ := integral_prod _ hF.integrable_sq
  rw [variance_eq_sub hF,integral_congr_ae eq,integral_sub hF.integrable_sq.integral_prod_left hg.integrable_sq,variance_eq_sub hg]
  change (∫ z, (F z)^2 ∂μ.prod ν)-(∫ z, F z ∂μ.prod ν)^2 =
      (∫ x, ∫ y, (F (x,y))^2 ∂ν ∂μ)-(∫ x, (G x)^2 ∂μ)+((∫ x, (G x)^2 ∂μ)-(∫ x, G x ∂μ)^2)
  rw [mean,sq]
  ring

/-- In the total-variance step, any square-integrable function of all the
undeleted coordinates can serve as the anchor. -/
theorem product_variance_anchor (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : α×β→ℝ} (mF : Measurable F) (hF : MemLp F 2 (μ.prod ν))
    (G : α→ℝ) (hG : MemLp G 2 μ) :
    variance F (μ.prod ν) ≤ (∫ z, (F z-G z.1)^2 ∂μ.prod ν) +
      variance (fun x => ∫ y, F (x,y) ∂ν) μ := by
  rw [product_variance_decomposition μ ν mF hF]
  refine add_le_add ?_ le_rfl
  have hd : MemLp (fun z => F z-G z.1) 2 (μ.prod ν) := hF.sub (hG.comp_fst ν)
  rw [integral_prod _ hd.integrable_sq]
  have hc : Integrable (fun x => variance (fun y => F (x,y)) ν) μ := by
    apply (hF.integrable_sq.integral_prod_left.sub (product_mean_memLp μ ν mF hF).integrable_sq).congr
    filter_upwards [sections_memLp_two μ ν mF hF] with x hx using (variance_eq_sub hx).symm
  apply integral_mono_ae hc hd.integrable_sq.integral_prod_left
  filter_upwards [sections_memLp_two μ ν mF hF] with x hx
  rw [← variance_sub_const hx.aestronglyMeasurable (G x)]
  exact variance_le_expectation_sq (hx.aestronglyMeasurable.sub aestronglyMeasurable_const)

end CriticalSliced.Sampling

namespace CriticalSliced.Sampling
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Mean value of a statistic conditionally on a fixed sample size. -/
noncomputable def sampleMean (μ : Measure Ω) (F : RandomSample Ω→ℝ) (n : ℕ) : ℝ :=
  ∫ x : Fin n→Ω, F ⟨n,x⟩ ∂Measure.pi (fun _ => μ)

lemma integral_poissonSample (μ : Measure Ω) [IsProbabilityMeasure μ] (k : ℝ≥0)
    {F : RandomSample Ω→ℝ} (mF : Measurable F) (hF : Integrable F (poissonSample k μ)) :
    (∫ z, F z ∂poissonSample k μ) = ∫ n, sampleMean μ F n ∂poissonMeasure k := by
  rw [poissonSample,integral_sum_measure hF,integral_poissonMeasure]
  apply tsum_congr
  intro n
  rw [integral_smul_measure,integral_map (measurable_sampleMk n).aemeasurable mF.aestronglyMeasurable]
  have he := poissonMeasure_real_singleton k n
  change (poissonMeasure k).real {n} • _ = _ • _
  rw [he]
  rfl

private lemma sq_shift_integral {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ) [IsProbabilityMeasure μ]
    {f : Λ→ℝ} (hf : MemLp f 2 μ) (c : ℝ) :
    (∫⁻ x, ENNReal.ofReal ((f x-c)^2) ∂μ) = evariance f μ + ENNReal.ofReal (((∫ x, f x ∂μ)-c)^2) := by
  let G (x : Λ) := f x-c
  have hG : MemLp G 2 μ := hf.sub (memLp_const c)
  have gI := hf.integrable (by norm_num : (1:ℝ≥0∞)≤2)
  have gmean : (∫ x, G x ∂μ) = (∫ x, f x ∂μ)-c := by
    dsimp [G]; rw [integral_sub gI (integrable_const c),integral_const]; simp
  have e := variance_eq_sub hG
  have ev : variance G μ = variance f μ := variance_sub_const hf.aestronglyMeasurable c
  rw [ev,gmean] at e
  change variance f μ = (∫ x, (f x-c)^2 ∂μ)-_ at e
  rw [← ofReal_integral_eq_lintegral_ofReal hG.integrable_sq (ae_of_all _ (fun x => sq_nonneg (f x-c))),
    ← hf.ofReal_variance_eq,← ENNReal.ofReal_add (variance_nonneg _ _) (sq_nonneg _)]
  exact congrArg ENNReal.ofReal (by linarith : (∫ x, (f x-c)^2 ∂μ) = _)

/-- Exact variance decomposition for a statistic of a Poisson-sized sample.
The variation among its conditional means carries the separate scalar Poisson law. -/
theorem poissonSample_variance_decomposition (μ : Measure Ω) [IsProbabilityMeasure μ] (k : ℝ≥0)
    {F : RandomSample Ω→ℝ} (mF : Measurable F) (hF : MemLp F 2 (poissonSample k μ))
    (fib : ∀ n : ℕ, MemLp (fun x : Fin n→Ω => F ⟨n,x⟩) 2 (Measure.pi (fun _ => μ))) :
    evariance F (poissonSample k μ) =
       (∑' n : ℕ, poissonMeasure k {n}*evariance (fun x : Fin n→Ω => F ⟨n,x⟩) (Measure.pi (fun _ => μ)))+
       evariance (sampleMean μ F) (poissonMeasure k) := by
  let c := ∫ z, F z ∂poissonSample k μ
  have hmean := integral_poissonSample μ k mF (hF.integrable (by norm_num))
  rw [evariance_eq_lintegral_ofReal,evariance_eq_lintegral_ofReal (X := sampleMean μ F)]
  change (∫⁻ z, ENNReal.ofReal ((F z-c)^2) ∂poissonSample k μ) = _
  rw [lintegral_poissonSample k μ (fun z => ENNReal.ofReal ((F z-c)^2)) (ENNReal.measurable_ofReal.comp ((mF.sub_const c).pow_const 2)),lintegral_countable',
    ← ENNReal.tsum_add]
  apply tsum_congr
  intro n
  rw [sq_shift_integral _ (fib n) c,mul_add]
  congr 1
  change poissonMeasure k {n}*ENNReal.ofReal ((sampleMean μ F n-c)^2) = _
  rw [show c=(∫ n, sampleMean μ F n ∂poissonMeasure k) from hmean,mul_comm]

/-- The count-indexed family of conditional means is square-integrable under the count law. -/
theorem poissonSample_means_memLp (μ : Measure Ω) [IsProbabilityMeasure μ] (k : ℝ≥0)
    {F : RandomSample Ω→ℝ} (mF : Measurable F) (hF : MemLp F 2 (poissonSample k μ))
    (fib : ∀ n : ℕ, MemLp (fun x : Fin n→Ω => F ⟨n,x⟩) 2 (Measure.pi (fun _ => μ))) :
    MemLp (sampleMean μ F) 2 (poissonMeasure k) := by
  have mS : Measurable (sampleMean μ F) := .of_discrete
  apply (memLp_two_iff_integrable_sq mS.aestronglyMeasurable).mpr
  refine ⟨(mS.pow_const 2).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have hf := hF.integrable_sq.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_enorm] at hf
  have normSq (x : ℝ) : ‖x^2‖ₑ = ENNReal.ofReal (x^2) := Real.enorm_of_nonneg (sq_nonneg _)
  simp only [Pi.pow_apply,normSq] at hf ⊢
  rw [lintegral_poissonSample k μ (fun z => ENNReal.ofReal ((F z)^2)) (ENNReal.measurable_ofReal.comp (mF.pow_const 2))] at hf
  rw [lintegral_countable']
  apply lt_of_le_of_lt _ hf
  apply ENNReal.tsum_le_tsum
  intro n
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left _ zero_le
  rw [← ofReal_integral_eq_lintegral_ofReal (fib n).integrable_sq (ae_of_all _ (fun x => sq_nonneg (F ⟨n,x⟩)))]
  exact ENNReal.ofReal_le_ofReal (sq_expectation_le _ (fib n))

end CriticalSliced.Sampling

namespace CriticalSliced.Sampling
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

private noncomputable abbrev iid (μ : Measure Ω) (n : ℕ) := Measure.pi (fun _ : Fin n => μ)

private abbrev consObs {n : ℕ} (a : Ω) (x : Fin n→Ω) : Fin (n+1)→Ω := Fin.cons a x

private lemma cons_preserves (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving (fun z : (Fin n→Ω)×Ω => consObs z.2 z.1) ((iid μ n).prod μ) (iid μ (n+1)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Ω) 0
  have hp : MeasurePreserving e (iid μ (n+1)) (μ.prod (iid μ n)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0
  have hi := (hp.symm e).comp (Measure.measurePreserving_swap (μ := iid μ n) (ν := μ))
  have eq : (e.symm ∘ Prod.swap) = (fun z : (Fin n→Ω)×Ω => consObs z.2 z.1) := by
    funext z
    exact Fin.insertNth_zero' z.2 z.1
  rwa [eq] at hi

private lemma swap_last_two {α : Type*} [MeasurableSpace α] (ρ : Measure α) (μ : Measure Ω)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] :
    MeasurePreserving (fun w : (α×Ω)×Ω => ((w.1.1,w.2),w.1.2)) ((ρ.prod μ).prod μ) ((ρ.prod μ).prod μ) := by
  have a := measurePreserving_prodAssoc ρ μ μ
  exact (a.symm MeasurableEquiv.prodAssoc).comp (((MeasurePreserving.id ρ).prod (Measure.measurePreserving_swap (μ:=μ) (ν:=μ))).comp a)

/-- Invariance of a finite-data statistic under reordering of its arguments. -/
def tupleSymmetric {n : ℕ} (f : (Fin n→Ω)→ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n→Ω), f (fun i => x (σ i)) = f x

private def liftPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) where
  toFun := Fin.cases 0 (fun i => (σ i).succ)
  invFun := Fin.cases 0 (fun i => (σ.symm i).succ)
  left_inv := by intro i; cases i using Fin.cases <;> simp
  right_inv := by intro i; cases i using Fin.cases <;> simp

private lemma symmetric_slice {n : ℕ} {f : (Fin (n+1)→Ω)→ℝ} (h : tupleSymmetric f) (a : Ω) :
    tupleSymmetric (fun x => f (consObs a x)) := by
  intro σ x
  have e : consObs a (fun i => x (σ i)) = (fun i => consObs a x (liftPerm σ i)) := by
    ext i
    cases i using Fin.cases <;> simp [consObs,liftPerm]
  dsimp only
  rw [e]
  exact h _ _

private lemma symmetric_swap {n : ℕ} {f : (Fin (n+2)→Ω)→ℝ} (h : tupleSymmetric f) (a b : Ω) (x : Fin n→Ω) :
    f (consObs a (consObs b x)) = f (consObs b (consObs a x)) := by
  let σ := Equiv.swap (0:Fin (n+2)) (0:Fin (n+1)).succ
  have e : (fun i => consObs b (consObs a x) (σ i)) = consObs a (consObs b x) := by
    ext i
    cases i using Fin.cases with
    | zero => simp [consObs,σ]
    | succ i =>
      cases i using Fin.cases with
      | zero => simp [consObs,σ]
      | succ j =>
        have ne : j.succ.succ ≠ (0:Fin (n+1)).succ := fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h)
        dsimp only [σ]
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) ne]
        simp [consObs]
  exact e ▸ h σ (consObs b (consObs a x))

private lemma symmetric_mean {n : ℕ} (μ : Measure Ω) {f : (Fin (n+1)→Ω)→ℝ} (hf : tupleSymmetric f) :
    tupleSymmetric (fun x => ∫ a, f (consObs a x) ∂μ) := by
  intro σ x
  exact integral_congr_ae (ae_of_all _ (fun a => symmetric_slice hf a σ x))

private lemma resampling_energy_contraction (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
    {f : (Fin (n+2)→Ω)→ℝ} {g : (Fin (n+1)→Ω)→ℝ}
    (mf : Measurable f) (mg : Measurable g) (sf : tupleSymmetric f)
    (hf : MemLp f 2 (iid μ (n+2))) (hg : MemLp g 2 (iid μ (n+1))) :
    (∫ w : (Fin n→Ω)×Ω, ((∫ a, f (consObs a (consObs w.2 w.1)) ∂μ)-(∫ a, g (consObs a w.1) ∂μ))^2
      ∂(iid μ n).prod μ) ≤
      ∫ z : (Fin (n+1)→Ω)×Ω, (f (consObs z.2 z.1)-g z.1)^2 ∂(iid μ (n+1)).prod μ := by
  let P := (iid μ n).prod μ
  let Q := (iid μ (n+1)).prod μ
  let φ (w : ((Fin n→Ω)×Ω)×Ω) := (consObs w.2 w.1.1,w.1.2)
  have hφ : MeasurePreserving φ (P.prod μ) Q :=
    ((cons_preserves μ n).prod (MeasurePreserving.id μ)).comp (swap_last_two (iid μ n) μ)
  let A (z : (Fin (n+1)→Ω)×Ω) := f (consObs z.2 z.1)
  let B (z : (Fin (n+1)→Ω)×Ω) := g z.1
  let E (w : ((Fin n→Ω)×Ω)×Ω) := A (φ w)-B (φ w)
  have mA : Measurable A := mf.comp (cons_preserves μ (n+1)).measurable
  have mB : Measurable B := mg.comp measurable_fst
  have mE : Measurable E := (mA.comp hφ.measurable).sub (mB.comp hφ.measurable)
  have hA : MemLp A 2 Q := hf.comp_measurePreserving (cons_preserves μ (n+1))
  have hB : MemLp B 2 Q := hg.comp_fst μ
  have aI := (hA.comp_measurePreserving hφ).integrable (by norm_num : (1:ℝ≥0∞)≤2)
  have bI := (hB.comp_measurePreserving hφ).integrable (by norm_num : (1:ℝ≥0∞)≤2)
  have hgmean : (fun w : (Fin n→Ω)×Ω => ((∫ a, f (consObs a (consObs w.2 w.1)) ∂μ)-(∫ a, g (consObs a w.1) ∂μ))^2) =ᵐ[P]
      fun w => (∫ a, E (w,a) ∂μ)^2 := by
    filter_upwards [aI.prod_right_ae,bI.prod_right_ae] with w ha hb
    change _ = (∫ a, A (φ (w,a))-B (φ (w,a)) ∂μ)^2
    change Integrable (fun a => A (φ (w,a))) μ at ha
    change Integrable (fun a => B (φ (w,a))) μ at hb
    rw [integral_sub ha hb]
    congr 2
    exact integral_congr_ae (ae_of_all _ (fun a => symmetric_swap sf a w.2 w.1))
  rw [integral_congr_ae hgmean]
  apply (product_mean_square_le P μ mE ((hA.comp_measurePreserving hφ).sub (hB.comp_measurePreserving hφ))).trans_eq
  change (∫ w, (A (φ w)-B (φ w))^2 ∂P.prod μ) = ∫ z, (A z-B z)^2 ∂Q
  have mm : Measurable (fun z => (A z-B z)^2) := (mA.sub mB).pow_const _
  exact (integral_map hφ.measurable.aemeasurable mm.aestronglyMeasurable).symm.trans (by rw [hφ.map_eq])

/-- Efron–Stein's deletion inequality for symmetric ordered i.i.d. data.
The anchor may be any square-integrable statistic of the remaining coordinates. -/
theorem iid_symmetric_efron_stein (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ)
    (f : (Fin (n+1)→Ω)→ℝ) (g : (Fin n→Ω)→ℝ) (mf : Measurable f) (mg : Measurable g)
    (sf : tupleSymmetric f) (hf : MemLp f 2 (iid μ (n+1))) (hg : MemLp g 2 (iid μ n)) :
    variance f (iid μ (n+1)) ≤ ((n:ℝ)+1)*
      ∫ z : (Fin n→Ω)×Ω, (f (consObs z.2 z.1)-g z.1)^2 ∂(iid μ n).prod μ := by
  induction n with
  | zero =>
    let F (z : (Fin 0→Ω)×Ω) := f (consObs z.2 z.1)
    have h0 : variance (fun x : Fin 0→Ω => ∫ a, F (x,a) ∂μ) (iid μ 0)=0 := by
      let x0 : Fin 0→Ω := Fin.elim0
      have eq (x : Fin 0→Ω) : x=x0 := Subsingleton.elim _ _
      have e : (fun x : Fin 0→Ω => ∫ a, F (x,a) ∂μ) = Function.const _ (∫ a, F (x0,a) ∂μ) := by
        funext x; rw [eq x]; rfl
      rw [e,variance_eq_integral (X := Function.const (Fin 0→Ω) (∫ a, F (x0,a) ∂μ)) measurable_const.aemeasurable]
      change (∫ _ : Fin 0→Ω, ((∫ a, F (x0,a) ∂μ) - (∫ _ : Fin 0→Ω, (∫ a, F (x0,a) ∂μ) ∂iid μ 0))^2 ∂iid μ 0)=0
      simp
    have h := product_variance_anchor (iid μ 0) μ (mf.comp (cons_preserves μ 0).measurable) (hf.comp_measurePreserving (cons_preserves μ 0)) g hg
    change variance F _ ≤ _+variance (fun x => ∫ a, F (x,a) ∂μ) _ at h
    rw [h0,add_zero,(cons_preserves μ 0).variance_fun_comp mf.aemeasurable] at h
    simpa using h
  | succ n ih =>
    let P := iid μ (n+1)
    let F (z : (Fin (n+1)→Ω)×Ω) := f (consObs z.2 z.1)
    let M (x : Fin (n+1)→Ω) := ∫ a, F (x,a) ∂μ
    let G (x : Fin n→Ω) := ∫ a, g (consObs a x) ∂μ
    let B := ∫ z : (Fin (n+1)→Ω)×Ω, (F z-g z.1)^2 ∂P.prod μ
    have mF : Measurable F := mf.comp (cons_preserves μ (n+1)).measurable
    have hF : MemLp F 2 (P.prod μ) := hf.comp_measurePreserving (cons_preserves μ (n+1))
    have mg' := mg.comp (cons_preserves μ n).measurable
    have hg' := hg.comp_measurePreserving (cons_preserves μ n)
    have h := product_variance_anchor P μ mF hF g hg
    change variance F (P.prod μ) ≤ B+variance M P at h
    have vF : variance F (P.prod μ)=variance f (iid μ (n+2)) := (cons_preserves μ (n+1)).variance_fun_comp mf.aemeasurable
    rw [vF] at h
    have hM := ih M G (mF.stronglyMeasurable.integral_prod_right').measurable
       (mg'.stronglyMeasurable.integral_prod_right').measurable (symmetric_mean μ sf)
       (product_mean_memLp P μ mF hF) (product_mean_memLp (iid μ n) μ mg' hg')
    have drop := resampling_energy_contraction μ mf mg sf hf hg
    have final : variance M P ≤ ((n:ℝ)+1)*B :=
      hM.trans (mul_le_mul_of_nonneg_left drop (by positivity))
    change variance f _ ≤ ((↑(n+1):ℝ)+1)*B
    push_cast
    linarith

end CriticalSliced.Sampling

namespace CriticalSliced.Sampling
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Dirichlet energy of appending one fresh independent mark to n i.i.d. observations. -/
noncomputable def markEnergy (μ : Measure Ω) (F : RandomSample Ω→ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ z : (Fin n→Ω)×Ω, ENNReal.ofReal ((F ⟨n+1,consObs z.2 z.1⟩ - F ⟨n,z.1⟩)^2) ∂(iid μ n).prod μ

private lemma poissonSample_memLp_fibre (μ : Measure Ω) [IsProbabilityMeasure μ] {k : ℝ≥0} (hk : 0<k)
    {F : RandomSample Ω→ℝ} (mF : Measurable F) (hF : MemLp F 2 (poissonSample k μ))
    (n : ℕ) : MemLp (fun x : Fin n→Ω => F ⟨n,x⟩) 2 (iid μ n) := by
  have mf := mF.comp (measurable_sampleMk n)
  apply (memLp_two_iff_integrable_sq mf.aestronglyMeasurable).mpr
  refine ⟨(mf.pow_const 2).aestronglyMeasurable,?_⟩
  have hf := hF.integrable_sq.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_enorm] at hf ⊢
  have normSq (a : ℝ) : ‖a^2‖ₑ = ENNReal.ofReal (a^2) := Real.enorm_of_nonneg (sq_nonneg _)
  simp only [Pi.pow_apply,normSq] at hf ⊢
  rw [lintegral_poissonSample k μ (fun z => ENNReal.ofReal ((F z)^2)) (ENNReal.measurable_ofReal.comp (mF.pow_const 2))] at hf
  have hterm : poissonMeasure k {n}*(∫⁻ x : Fin n→Ω, ENNReal.ofReal ((F ⟨n,x⟩)^2) ∂iid μ n)<⊤ :=
    (ENNReal.le_tsum n).trans_lt hf
  have positive : poissonMeasure k {n}≠0 := by
    rw [poissonMeasure_singleton,ENNReal.ofReal_ne_zero_iff,← poissonMeasure_real_singleton]
    exact poissonMeasure_real_singleton_pos n hk
  apply lt_top_iff_ne_top.mpr
  intro h
  change (∫⁻ x : Fin n→Ω, ENNReal.ofReal ((F ⟨n,x⟩)^2) ∂iid μ n)=⊤ at h
  rw [h,ENNReal.mul_top positive] at hterm
  exact lt_irrefl _ hterm

private lemma prep_integral (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ)
    {f : (Fin (n+1)→Ω)→ℝ} (mf : Measurable f) :
    (∫ z : (Fin n→Ω)×Ω, f (consObs z.2 z.1) ∂(iid μ n).prod μ) = ∫ x, f x ∂iid μ (n+1) := by
  have mp := cons_preserves μ n
  exact (integral_map mp.measurable.aemeasurable mf.aestronglyMeasurable).symm.trans (by rw [mp.map_eq])

private lemma conditional_mean_increment (μ : Measure Ω) [IsProbabilityMeasure μ] {F : RandomSample Ω→ℝ}
    (mF : Measurable F) (fib : ∀ n : ℕ, MemLp (fun x : Fin n→Ω => F ⟨n,x⟩) 2 (iid μ n)) (n : ℕ) :
    ENNReal.ofReal ((sampleMean μ F (n+1)-sampleMean μ F n)^2) ≤ markEnergy μ F n := by
  let P := (iid μ n).prod μ
  let A (z : (Fin n→Ω)×Ω) := F ⟨n+1,consObs z.2 z.1⟩
  let B (z : (Fin n→Ω)×Ω) := F ⟨n,z.1⟩
  have hA : MemLp A 2 P := (fib (n+1)).comp_measurePreserving (cons_preserves μ n)
  have hB : MemLp B 2 P := (fib n).comp_fst μ
  have hD : MemLp (fun z => A z-B z) 2 P := hA.sub hB
  have a : (∫ z, A z ∂P) = sampleMean μ F (n+1) := prep_integral μ n (mF.comp (measurable_sampleMk _))
  have b : (∫ z, B z ∂P) = sampleMean μ F n := by
    dsimp only [B,P,sampleMean]; rw [integral_fun_fst (fun x : Fin n→Ω => F ⟨n,x⟩)]; simp
  have h := sq_expectation_le P hD
  rw [integral_sub (hA.integrable (by norm_num)) (hB.integrable (by norm_num)),a,b] at h
  apply (ENNReal.ofReal_le_ofReal h).trans_eq
  exact ofReal_integral_eq_lintegral_ofReal hD.integrable_sq (ae_of_all _ (fun z => sq_nonneg (A z-B z)))

private lemma fibre_variance_add_one (μ : Measure Ω) [IsProbabilityMeasure μ] (F : RandomSample Ω→ℝ)
    (mF : Measurable F) (sF : ∀ n, tupleSymmetric (fun x : Fin n→Ω => F ⟨n,x⟩))
    (fib : ∀ n, MemLp (fun x : Fin n→Ω => F ⟨n,x⟩) 2 (iid μ n)) (n : ℕ) :
    evariance (fun x : Fin (n+1)→Ω => F ⟨n+1,x⟩) (iid μ (n+1)) ≤ ((n:ℝ≥0∞)+1)*markEnergy μ F n := by
  have h := iid_symmetric_efron_stein μ n _ _ (mF.comp (measurable_sampleMk (n+1))) (mF.comp (measurable_sampleMk n))
    (sF (n+1)) (fib (n+1)) (fib n)
  have hD : MemLp (fun z : (Fin n→Ω)×Ω => F ⟨n+1,consObs z.2 z.1⟩ - F ⟨n,z.1⟩) 2 ((iid μ n).prod μ) :=
    ((fib (n+1)).comp_measurePreserving (cons_preserves μ n)).sub ((fib n).comp_fst μ)
  rw [← (fib (n+1)).ofReal_variance_eq]
  apply (ENNReal.ofReal_le_ofReal h).trans_eq
  rw [ENNReal.ofReal_mul (show (0:ℝ)≤n+1 by positivity),ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,ENNReal.ofReal_natCast,ENNReal.ofReal_one]
  congr 1
  exact ofReal_integral_eq_lintegral_ofReal hD.integrable_sq (ae_of_all _ (fun z => sq_nonneg _))

private lemma empty_sample_evariance (μ : Measure Ω) [IsProbabilityMeasure μ] (F : RandomSample Ω→ℝ) :
    evariance (fun x : Fin 0→Ω => F ⟨0,x⟩) (iid μ 0) = 0 := by
  let x0 : Fin 0→Ω := Fin.elim0
  have eq (x : Fin 0→Ω) : F ⟨0,x⟩ = F ⟨0,x0⟩ := by rw [Subsingleton.elim x x0]
  rw [evariance_eq_lintegral_ofReal]
  simp_rw [eq]
  simp

/-- Poincaré inequality for an arbitrary symmetric square-integrable statistic of a Poisson
number of i.i.d. marks. The factor two includes both the conditional configuration variance
and the variance due to the count. The explicit energy uses a single fresh observation. -/
theorem marked_poisson_variance (μ : Measure Ω) [IsProbabilityMeasure μ] (k : ℝ≥0) (hk : 0<k)
    (F : RandomSample Ω→ℝ) (mF : Measurable F) (hF : MemLp F 2 (poissonSample k μ))
    (sF : ∀ n, tupleSymmetric (fun x : Fin n→Ω => F ⟨n,x⟩)) :
    evariance F (poissonSample k μ) ≤ 2*(k:ℝ≥0∞)*(∑' n : ℕ, poissonMeasure k {n}*markEnergy μ F n) := by
  let V (n : ℕ) := evariance (fun x : Fin n→Ω => F ⟨n,x⟩) (iid μ n)
  let E := ∑' n : ℕ, poissonMeasure k {n}*markEnergy μ F n
  have fib := poissonSample_memLp_fibre μ hk mF hF
  have first : (∑' n : ℕ, poissonMeasure k {n}*V n) ≤ (k:ℝ≥0∞)*E := by
    rw [tsum_eq_zero_add' ENNReal.summable,show V 0=0 from empty_sample_evariance μ F,mul_zero,zero_add]
    change (∑' n : ℕ, poissonMeasure k {n+1}*V (n+1)) ≤ (k:ℝ≥0∞)*∑' n : ℕ, poissonMeasure k {n}*markEnergy μ F n
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro n
    calc
      _ ≤ poissonMeasure k {n+1}*(((n:ℝ≥0∞)+1)*markEnergy μ F n) :=
        mul_le_mul_of_nonneg_left (fibre_variance_add_one μ F mF sF fib n) zero_le
      _ = _ := by rw [← mul_assoc,poisson_mass_shift,mul_assoc]
  have second : evariance (sampleMean μ F) (poissonMeasure k) ≤ (k:ℝ≥0∞)*E := by
    apply (Ranks.poisson_count_variance k _ (poissonSample_means_memLp μ k mF hF fib)).trans
    apply mul_le_mul_of_nonneg_left _ zero_le
    rw [lintegral_countable']
    apply ENNReal.tsum_le_tsum
    intro n
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (conditional_mean_increment μ mF fib n) zero_le
  rw [poissonSample_variance_decomposition μ k mF hF fib]
  exact (add_le_add first second).trans_eq (by dsimp only [E]; rw [two_mul,add_mul])

end CriticalSliced.Sampling

namespace CriticalSliced.Sampling
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

private abbrev delTuple {n : ℕ} (x : Fin (n+1)→Ω) (i : Fin (n+1)) : Fin n→Ω := fun j => x (i.succAbove j)

private lemma prepend_delete_perm {n : ℕ} (x : Fin (n+1)→Ω) (i : Fin (n+1)) :
    consObs (x i) (delTuple x i) = fun j => x (i.cycleRange.symm j) := by
  ext j
  cases j using Fin.cases <;> simp [consObs,delTuple]

/-- Sum over all actual observations of the squared change under deletion. -/
noncomputable def deletionEnergy (F : RandomSample Ω→ℝ) : RandomSample Ω→ℝ≥0∞
  | ⟨0,_⟩ => 0
  | ⟨n+1,x⟩ => ∑ i : Fin (n+1), ENNReal.ofReal ((F ⟨n+1,x⟩-F ⟨n,delTuple x i⟩)^2)

private lemma measurable_delete {n : ℕ} (i : Fin (n+1)) : Measurable (fun x : Fin (n+1)→Ω => delTuple x i) :=
  measurable_pi_lambda _ (fun j => measurable_pi_apply (i.succAbove j))

lemma measurable_deletionEnergy {F : RandomSample Ω→ℝ} (mf : Measurable F) : Measurable (deletionEnergy F) := by
  intro s hs
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  cases n with
  | zero => exact (measurable_const : Measurable (fun _ : Fin 0→Ω => (0:ℝ≥0∞))) hs
  | succ n =>
    apply (Finset.measurable_sum _ (fun (i : Fin (n+1)) _ => ENNReal.measurable_ofReal.comp
      (((mf.comp (measurable_sampleMk (n+1))).sub ((mf.comp (measurable_sampleMk n)).comp (measurable_delete i))).pow_const 2))) hs

private lemma all_deletions_integral (μ : Measure Ω) [IsProbabilityMeasure μ] (F : RandomSample Ω→ℝ)
    (mf : Measurable F) (sF : ∀ n, tupleSymmetric (fun x : Fin n→Ω => F ⟨n,x⟩)) (n : ℕ) :
    (∫⁻ x : Fin (n+1)→Ω, deletionEnergy F ⟨n+1,x⟩ ∂iid μ (n+1)) = ((n:ℝ≥0∞)+1)*markEnergy μ F n := by
  let T (z : (Fin n→Ω)×Ω) := ENNReal.ofReal ((F ⟨n+1,consObs z.2 z.1⟩-F ⟨n,z.1⟩)^2)
  have mT : Measurable T := ENNReal.measurable_ofReal.comp ((((mf.comp (measurable_sampleMk (n+1))).comp
    (cons_preserves μ n).measurable).sub ((mf.comp (measurable_sampleMk n)).comp measurable_fst)).pow_const 2)
  let e (i : Fin (n+1)) (x : Fin (n+1)→Ω) := (delTuple x i,x i)
  have mp (i : Fin (n+1)) : MeasurePreserving (e i) (iid μ (n+1)) ((iid μ n).prod μ) :=
    Measure.measurePreserving_swap.comp (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) i)
  have same (i : Fin (n+1)) (x : Fin (n+1)→Ω) : F ⟨n+1,consObs (x i) (delTuple x i)⟩ = F ⟨n+1,x⟩ := by
    rw [prepend_delete_perm]
    exact sF _ _ _
  have row (x : Fin (n+1)→Ω) : deletionEnergy F ⟨n+1,x⟩ = ∑ i, T (e i x) := by
    simp only [deletionEnergy,T,e,same]
  simp_rw [row]
  rw [lintegral_finsetSum (f := fun i (x : Fin (n+1)→Ω) => T (e i x)) univ (fun i _ => mT.comp (mp i).measurable)]
  have single (i : Fin (n+1)) : (∫⁻ x, T (e i x) ∂iid μ (n+1)) = markEnergy μ F n := (mp i).lintegral_comp mT
  simp_rw [single]
  simp

/-- Marked Poisson Poincaré in its deletion form. This can be combined
with pathwise bounds summed over actual sample ranks, including ties. -/
theorem marked_poisson_deletion (μ : Measure Ω) [IsProbabilityMeasure μ] (k : ℝ≥0) (hk : 0<k)
    (F : RandomSample Ω→ℝ) (mf : Measurable F) (hf : MemLp F 2 (poissonSample k μ))
    (sF : ∀ n, tupleSymmetric (fun x : Fin n→Ω => F ⟨n,x⟩)) :
    evariance F (poissonSample k μ) ≤ 2*∫⁻ z, deletionEnergy F z ∂poissonSample k μ := by
  apply (marked_poisson_variance μ k hk F mf hf sF).trans_eq
  rw [lintegral_poissonSample k μ _ (measurable_deletionEnergy mf),tsum_eq_zero_add' ENNReal.summable
    (f := fun n : ℕ => poissonMeasure k {n}*∫⁻ x : Fin n→Ω, deletionEnergy F ⟨n,x⟩ ∂iid μ n)]
  simp only [deletionEnergy,lintegral_zero,mul_zero,zero_add]
  rw [mul_assoc,← ENNReal.tsum_mul_left]
  congr 1
  apply tsum_congr
  intro n
  change (k:ℝ≥0∞)*(poissonMeasure k {n}*markEnergy μ F n) =
      poissonMeasure k {n+1}*(∫⁻ x : Fin (n+1)→Ω, deletionEnergy F ⟨n+1,x⟩ ∂iid μ (n+1))
  rw [all_deletions_integral μ F mf sF,← mul_assoc,← mul_assoc,poisson_mass_shift]

end CriticalSliced.Sampling

namespace CriticalSliced.Sampling
open MeasureTheory Set Finset
open scoped NNReal ENNReal

private lemma count_perm {n : ℕ} (x : Fin n→ℝ) (σ : Equiv.Perm (Fin n)) (U : Set ℝ) :
    sampleCount U ⟨n,fun i => x (σ i)⟩ = sampleCount U ⟨n,x⟩ := by
  classical
  simp only [sampleCount_sum]
  exact Equiv.sum_comp σ (fun i => if x i∈U then (1:ℕ) else 0)

private lemma half_count_congr (p k K η : ℝ) (z w : RandomSample ℝ×RandomSample ℝ)
    (a : ∀ t : ℝ, sampleCount (Ioi t) z.1=sampleCount (Ioi t) w.1)
    (b : ∀ t : ℝ, sampleCount (Ioi t) z.2=sampleCount (Ioi t) w.2) :
    halfEstimator p k K η z=halfEstimator p k K η w := by
  unfold halfEstimator
  simp_rw [a,b]

lemma halfEstimator_symmetric_left (p k K η : ℝ) (w : RandomSample ℝ) (n : ℕ) :
    tupleSymmetric (fun x : Fin n→ℝ => halfEstimator p k K η (⟨n,x⟩,w)) :=
  fun σ x => half_count_congr p k K η _ _ (fun t => count_perm x σ _) (fun _ => rfl)

lemma halfEstimator_symmetric_right (p k K η : ℝ) (z : RandomSample ℝ) (n : ℕ) :
    tupleSymmetric (fun y : Fin n→ℝ => halfEstimator p k K η (z,⟨n,y⟩)) :=
  fun σ x => half_count_congr p k K η _ _ (fun _ => rfl) (fun t => count_perm x σ _)

private noncomputable def descendingPerm {n : ℕ} (x : Fin n→ℝ) := Tuple.sort (fun i => -x i)

private lemma descending_perm_spec {n : ℕ} (x : Fin n→ℝ) : Antitone (fun i => x (descendingPerm x i)) := by
  intro i j hij
  exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -x i) hij)

private lemma restore_count {n : ℕ} (x : Fin (n+1)→ℝ) (i : Fin (n+1)) (t : ℝ) :
    sampleCount (Ioi t) (prependMark (x i) ⟨n,delTuple x i⟩) = sampleCount (Ioi t) ⟨n+1,x⟩ := by
  change sampleCount _ ⟨n+1,consObs (x i) (delTuple x i)⟩=_
  rw [prepend_delete_perm]
  exact count_perm _ _ _

private lemma del_rank_lower {n : ℕ} (x : Fin (n+1)→ℝ) (i : Fin (n+1)) (t : ℝ) (ht : t<x i) :
    ((descendingPerm x).symm i).val ≤ sampleCount (Ioi t) ⟨n,delTuple x i⟩ := by
  classical
  let σ := descendingPerm x
  let j := σ.symm i
  have hx : t<x (σ j) := by simpa [j] using ht
  have gt := (Tuple.lt_card_gt_iff_apply_gt_of_antitone (j:=j) (descending_perm_spec x)).mpr hx
  change j.val < sampleCount (Ioi t) ⟨n+1,fun s => x (σ s)⟩ at gt
  rw [count_perm,← restore_count x i t,sampleCount_prepend,if_pos (show x i∈Ioi t from ht)] at gt
  exact Nat.lt_succ_iff.mp gt

/-- Common deterministic coefficient of the mark's positive pth power
in the integrated bounded-difference calculation. -/
noncomputable def markScale (p k K η : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (markIncrementConstant k K η)*ENNReal.ofReal (2^(p-1)/(p-1)) / ENNReal.ofReal p

private lemma square_mark_bound {p k K η u h : ℝ}
    (hu : ENNReal.ofReal |u| ≤ ENNReal.ofReal (markIncrementConstant k K η)*
      (ENNReal.ofReal (2^(p-1)/(p-1))*(ENNReal.ofReal ((max h 0)^p)/ENNReal.ofReal p))) :
    ENNReal.ofReal (u^2) ≤ (markScale p k K η)^2*ENNReal.ofReal ((max h 0)^(2*p)) := by
  have he : ENNReal.ofReal |u| ≤ markScale p k K η * ENNReal.ofReal ((max h 0)^p) := by
    apply hu.trans_eq
    simp only [markScale,div_eq_mul_inv]; ac_rfl
  have hs := pow_le_pow_left' he 2
  have eq : ((max h 0)^p)^2 = (max h 0)^(2*p) := by rw [mul_comm,Real.rpow_mul (le_max_right _ _),Real.rpow_two]
  simpa only [mul_pow,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs,
     ← ENNReal.ofReal_pow (Real.rpow_nonneg (le_max_right h 0) p),eq] using hs

/-- Outer deletion energies cost at most the empirical 2p moment, pathwise on both samples. -/
theorem outer_deletion_bound {p k K η : ℝ} (hp : 1<p) (hk : 0<k) (hK : 1≤K) (hη : 0<η)
    (z w : RandomSample ℝ) :
    deletionEnergy (fun y => halfEstimator p k K η (z,y)) w ≤
      (markScale p k K η)^2*∑ i : Fin w.1, ENNReal.ofReal ((max (w.2 i) 0)^(2*p)) := by
  rcases w with ⟨m,Y⟩
  cases m with
  | zero => simp [deletionEnergy]
  | succ m =>
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have eq := half_count_congr p k K η (z,prependMark (Y i) ⟨m,delTuple Y i⟩) (z,⟨m+1,Y⟩)
      (fun _ => rfl) (restore_count Y i)
    have h := outer_mark_diff hp hk hK hη (Y i) z ⟨m,delTuple Y i⟩
    rw [eq] at h
    exact square_mark_bound h

/-- Sum of all inner deletion costs. Reordering the observed tuple gives a deterministic
rank to every index, including tied observations, so only H+6 copies of the outer
critical moment are required. -/
theorem inner_deletion_bound {p k K η : ℝ} (hp : 1<p) (hk : 0<k) (hK : 1≤K) (hη : 0<η)
    (H : ℕ) (hH : 6*(K+2)≤(H:ℝ)) (z w : RandomSample ℝ) :
    deletionEnergy (fun x => halfEstimator p k K η (x,w)) z ≤
      (markScale p k K η)^2*(ENNReal.ofReal ((H:ℝ)+6)*∑ i : Fin w.1, ENNReal.ofReal ((max (w.2 i) 0)^(2*p))) := by
  rcases w with ⟨N,Y⟩
  rcases z with ⟨m,X⟩
  cases m with
  | zero => exact zero_le
  | succ m =>
    let σ := descendingPerm X
    let τ := descendingPerm Y
    let Z (j : Fin N) := Y (τ j)
    have hZ : Antitone Z := descending_perm_spec Y
    let C := (markScale p k K η)^2
    let ht (r : ℕ) := Ranks.rankHeight Z H r
    have ht0 (r : ℕ) : 0≤ht r := Ranks.positiveOrder_nonneg _ _
    let W (r : ℕ) := ENNReal.ofReal ((ht r)^(2*p))
    have one (i : Fin (m+1)) :
        ENNReal.ofReal ((halfEstimator p k K η (⟨m+1,X⟩,⟨N,Y⟩)-halfEstimator p k K η (⟨m,delTuple X i⟩,⟨N,Y⟩))^2) ≤ C*W (σ.symm i).val := by
      let rest : RandomSample ℝ := ⟨m,delTuple X i⟩
      have h := inner_mark_diff hp hk hK hη rest Z hZ (X i) (σ.symm i).val H
        (fun t ht => del_rank_lower X i t ht) hH
      have a := half_count_congr p k K η (prependMark (X i) rest,⟨N,Z⟩) (⟨m+1,X⟩,⟨N,Y⟩)
        (restore_count X i) (fun t => count_perm Y τ _)
      have b := half_count_congr p k K η (rest,⟨N,Z⟩) (rest,⟨N,Y⟩)
        (fun _ => rfl) (fun t => count_perm Y τ _)
      rw [a,b] at h
      simpa only [max_eq_left (ht0 (σ.symm i).val),ht,C,W] using square_mark_bound h
    calc
      _ ≤ ∑ i : Fin (m+1), C*W (σ.symm i).val := Finset.sum_le_sum (fun i _ => one i)
      _ = C*∑ i : Fin (m+1), W i.val := by rw [← Finset.mul_sum,(Equiv.sum_comp σ.symm (fun i => W i.val))]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ zero_le
        have budget := Ranks.rankHeight_moment_sum Z m H (show 0<2*p by linarith)
        rw [show (∑ i : Fin N, (max (Z i) 0)^(2*p))=∑ i : Fin N, (max (Y i) 0)^(2*p) from Equiv.sum_comp τ (fun i => (max (Y i) 0)^(2*p))] at budget
        have e := ENNReal.ofReal_le_ofReal budget
        rw [ENNReal.ofReal_sum_of_nonneg (fun r _ => Real.rpow_nonneg (ht0 r) (2*p)),
          ENNReal.ofReal_mul (by positivity : (0:ℝ)≤H+6),ENNReal.ofReal_sum_of_nonneg (fun i _ => Real.rpow_nonneg (le_max_right (Y i) 0) (2*p))] at e
        rw [← Fin.sum_univ_eq_sum_range] at e
        exact e

end CriticalSliced.Sampling

namespace CriticalSliced.Sampling
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

private lemma variance_section_integrable (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {F : α×β→ℝ} (mF : Measurable F) (hF : MemLp F 2 (μ.prod ν)) :
    Integrable (fun x => variance (fun y => F (x,y)) ν) μ := by
  apply (hF.integrable_sq.integral_prod_left.sub (product_mean_memLp μ ν mF hF).integrable_sq).congr
  filter_upwards [sections_memLp_two μ ν mF hF] with x hx using (variance_eq_sub hx).symm

/-- Variance tensorization for two independent complete samples. No independence between
thresholds evaluated on the same sample is required. -/
theorem product_evariance_tensorization (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {F : α×β→ℝ} (mF : Measurable F) (hF : MemLp F 2 (μ.prod ν)) :
    evariance F (μ.prod ν) ≤
      (∫⁻ x, evariance (fun y => F (x,y)) ν ∂μ) + (∫⁻ y, evariance (fun x => F (x,y)) μ ∂ν) := by
  let G (x : α) := ∫ y, F (x,y) ∂ν
  let H (y : β) := ∫ x, F (x,y) ∂μ
  let D (z : α×β) := F z-H z.2
  have mH : Measurable H := (mF.stronglyMeasurable.integral_prod_left' (μ:=μ)).measurable
  have mD : Measurable D := mF.sub (mH.comp measurable_snd)
  have hSwap := hF.comp_measurePreserving (Measure.measurePreserving_swap (μ:=ν) (ν:=μ))
  have mSwap : Measurable (fun w : β×α => F (w.2,w.1)) := mF.comp measurable_swap
  have hG := product_mean_memLp μ ν mF hF
  have hH : MemLp H 2 ν := product_mean_memLp ν μ mSwap hSwap
  have hD : MemLp D 2 (μ.prod ν) := hF.sub (hH.comp_snd μ)
  have iH := hH.integrable (by norm_num : (1:ℝ≥0∞)≤2)
  have iF := hF.integrable (by norm_num : (1:ℝ≥0∞)≤2)
  have m : (∫ x, G x ∂μ) = ∫ y, H y ∂ν := integral_integral_swap iF
  have eq : (fun x => (G x - (∫ a, G a ∂μ))^2) =ᵐ[μ] (fun x => (∫ y, D (x,y) ∂ν)^2) := by
    filter_upwards [iF.prod_right_ae] with x hx
    dsimp only [D,G]
    change _ = (∫ y, F (x,y)-H y ∂ν)^2
    rw [integral_sub hx iH,← m]
  have bound : variance G μ ≤ ∫ y, variance (fun x => F (x,y)) μ ∂ν := by
    rw [variance_eq_integral (X:=G) hG.aemeasurable,integral_congr_ae eq]
    apply (product_mean_square_le μ ν mD hD).trans_eq
    rw [integral_prod_symm (fun z => (D z)^2) hD.integrable_sq]
    apply integral_congr_ae
    filter_upwards with y
    exact (variance_eq_integral (X:=fun x => F (x,y)) (mF.comp (measurable_id.prodMk measurable_const)).aemeasurable).symm
  have realBound : variance F (μ.prod ν) ≤
      (∫ x, variance (fun y => F (x,y)) ν ∂μ)+(∫ y, variance (fun x => F (x,y)) μ ∂ν) := by
    rw [product_variance_decomposition μ ν mF hF]
    exact add_le_add le_rfl bound
  have a := variance_section_integrable μ ν mF hF
  have b := variance_section_integrable ν μ mSwap hSwap
  have z₁ := ae_of_all μ (fun x => variance_nonneg (fun y => F (x,y)) ν)
  have z₂ := ae_of_all ν (fun y => variance_nonneg (fun x => F (x,y)) μ)
  rw [← hF.ofReal_variance_eq]
  apply (ENNReal.ofReal_le_ofReal realBound).trans_eq
  rw [ENNReal.ofReal_add (integral_nonneg_of_ae z₁) (integral_nonneg_of_ae z₂),
     ofReal_integral_eq_lintegral_ofReal a z₁,ofReal_integral_eq_lintegral_ofReal b z₂]
  congr 1
  · apply lintegral_congr_ae
    filter_upwards [sections_memLp_two μ ν mF hF] with x hx using hx.ofReal_variance_eq
  · apply lintegral_congr_ae
    filter_upwards [sections_memLp_two ν μ mSwap hSwap] with y hy using hy.ofReal_variance_eq

end CriticalSliced.Sampling

namespace CriticalSliced.Sampling
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

/-- Unnormalized positive sample moment at exponent q. -/
noncomputable def positiveSampleMoment (q : ℝ) (z : RandomSample ℝ) : ℝ≥0∞ :=
  ∑ i : Fin z.1, ENNReal.ofReal ((max (z.2 i) 0)^q)

lemma measurable_positiveSampleMoment (q : ℝ) : Measurable (positiveSampleMoment q) := by
  intro s hs
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  exact (show Measurable (fun x : Fin n→ℝ => ∑ i, ENNReal.ofReal ((max (x i) 0)^q)) from
    Finset.measurable_sum univ (fun i _ => ENNReal.measurable_ofReal.comp (((measurable_pi_apply i).max measurable_const).pow_const q))) hs

/-- Unconditional variance of the actual estimator on two independent marked Poisson
samples. The gain from empirical ranks is explicit and uniform in both sample sizes and laws. -/
theorem halfEstimator_variance (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p K η : ℝ} (k : ℝ≥0) (hp : 1<p) (hk : 0<k) (hK : 1≤K) (hη : 0<η)
    (H : ℕ) (hH : 6*(K+2)≤(H:ℝ)) (hm : (∫⁻ t, (ENNReal.ofReal |t|)^(2*p) ∂ν)<⊤) :
    evariance (halfEstimator p k K η) ((poissonSample k μ).prod (poissonSample k ν)) ≤
      2*(markScale p k K η)^2*(1+ENNReal.ofReal ((H:ℝ)+6))*((k:ℝ≥0∞)*(∫⁻ t, (ENNReal.ofReal |t|)^(2*p) ∂ν)) := by
  let A := poissonSample k μ
  let B := poissonSample k ν
  let T := halfEstimator p k K η
  let M := positiveSampleMoment (2*p)
  let c := (markScale p k K η)^2
  let h := ENNReal.ofReal ((H:ℝ)+6)
  let L := ∫⁻ w, M w ∂B
  let J := (k:ℝ≥0∞)*(∫⁻ t, (ENNReal.ofReal |t|)^(2*p) ∂ν)
  have hk0 : (0:ℝ)<k := hk
  have mM : Measurable M := measurable_positiveSampleMoment _
  have hL : L≤J := by
    dsimp only [L,M,positiveSampleMoment,B,J]
    rw [poissonSample_sum_lintegral ν k (fun t => ENNReal.ofReal ((max t 0)^(2*p))) (by fun_prop)]
    exact mul_le_mul_of_nonneg_left (pos_moment_le ν (by linarith)) zero_le
  have mT : Measurable T := measurable_halfEstimator _ _ _ _
  have hT : MemLp T 2 (A.prod B) := halfEstimator_memLp_two μ ν k hp hk (by linarith) hη hm
  have outer : (∫⁻ z, evariance (fun w => T (z,w)) B ∂A) ≤ 2*(c*L) := by
    calc
      _ ≤ ∫⁻ _z : RandomSample ℝ, 2*(c*L) ∂A := by
        apply lintegral_mono_ae
        filter_upwards [sections_memLp_two A B mT hT] with z hz
        have b := marked_poisson_deletion ν k hk (fun w => T (z,w)) (mT.comp (measurable_const.prodMk measurable_id)) hz
          (halfEstimator_symmetric_right p k K η z)
        apply b.trans
        apply mul_le_mul_of_nonneg_left _ zero_le
        apply (lintegral_mono (fun w => outer_deletion_bound hp hk0 hK hη z w)).trans_eq
        exact lintegral_const_mul c mM
      _ = _ := by simp [A]
  have inner : (∫⁻ w, evariance (fun z => T (z,w)) A ∂B) ≤ 2*(c*(h*L)) := by
    have hs := hT.comp_measurePreserving (Measure.measurePreserving_swap (μ:=B) (ν:=A))
    have ms : Measurable (fun w : RandomSample ℝ×RandomSample ℝ => T (w.2,w.1)) := mT.comp measurable_swap
    calc
      _ ≤ ∫⁻ w, 2*(c*(h*M w)) ∂B := by
        apply lintegral_mono_ae
        filter_upwards [sections_memLp_two B A ms hs] with w hw
        have b := marked_poisson_deletion μ k hk (fun z => T (z,w)) (mT.comp (measurable_id.prodMk measurable_const)) hw
          (halfEstimator_symmetric_left p k K η w)
        apply b.trans
        apply mul_le_mul_of_nonneg_left _ zero_le
        apply (lintegral_mono (fun z => inner_deletion_bound hp hk0 hK hη H hH z w)).trans_eq
        change (∫⁻ _z : RandomSample ℝ, c*(h*M w) ∂A)=c*(h*M w)
        simp [A]
      _ = _ := by
        rw [lintegral_const_mul 2 (f:=fun w => c*(h*M w)) (measurable_const.mul (measurable_const.mul mM)),
          lintegral_const_mul c (f:=fun w => h*M w) (measurable_const.mul mM),lintegral_const_mul h mM]
  apply (product_evariance_tensorization A B mT hT).trans
  apply (add_le_add outer inner).trans
  change 2*(c*L)+2*(c*(h*L)) ≤ 2*c*(1+h)*J
  have eq : 2*(c*L)+2*(c*(h*L))=2*c*(1+h)*L := by ring
  rw [eq]
  exact mul_le_mul_of_nonneg_left hL zero_le

end CriticalSliced.Sampling

namespace CriticalSliced.Sampling
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- Expected absolute error bounded by the square root of variance plus absolute bias. -/
theorem absolute_risk_of_bias_variance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {T : Ω→ℝ} (hT : MemLp T 2 μ) (v : ℝ) :
    (∫⁻ z, ENNReal.ofReal |T z-v| ∂μ) ≤ (evariance T μ)^(1/2:ℝ) + ENNReal.ofReal |(∫ z, T z ∂μ)-v| := by
  let m := ∫ z, T z ∂μ
  have hc : MemLp (fun z => T z - m) 2 μ := hT.sub (memLp_const m)
  have ha : MemLp (fun z => |T z-m|) 2 μ := by simpa only [Real.norm_eq_abs] using hc.norm
  have hsq := sq_expectation_le μ ha
  simp only [sq_abs] at hsq
  rw [← variance_eq_integral hT.aemeasurable] at hsq
  have hs : (∫ z, |T z-m| ∂μ) ≤ Real.sqrt (variance T μ) :=
    (Real.le_sqrt (integral_nonneg (fun z => abs_nonneg (T z-m))) (variance_nonneg _ _)).mpr hsq
  have haI := ha.integrable (by norm_num : (1:ℝ≥0∞)≤2)
  have he : (∫⁻ z, ENNReal.ofReal |T z-m| ∂μ) ≤ (evariance T μ)^(1/2:ℝ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal haI (ae_of_all _ (fun z => abs_nonneg _)),
      ← hT.ofReal_variance_eq,ENNReal.ofReal_rpow_of_nonneg (variance_nonneg _ _) (by norm_num : (0:ℝ)≤1/2),← Real.sqrt_eq_rpow]
    exact ENNReal.ofReal_le_ofReal hs
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal |T z-m|+ENNReal.ofReal |m-v| ∂μ := by
      apply lintegral_mono
      intro z
      dsimp only
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (abs_sub_le (T z) m v)
    _ = (∫⁻ z, ENNReal.ofReal |T z-m| ∂μ)+ENNReal.ofReal |m-v| := by
      rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
    _ ≤ _ := add_le_add he le_rfl

/-- A fixed bandwidth parameter yields a uniform explicit add-one constant.
The estimate holds over the full large-sample regime used in the minimax theorem. -/
theorem markIncrement_large {k K : ℝ} (hk : 0<k) (hK : 128≤K) :
    markIncrementConstant k K (1/64) ≤ 100*K*Real.exp (K/128)/k := by
  let E := Real.exp (K/128)
  have e1 : 1≤E := Real.one_le_exp (by linarith : (0:ℝ)≤K/128)
  have e0 : 0≤E := by linarith
  have ke : 1≤K*E := by nlinarith only [mul_le_mul_of_nonneg_left e1 (show 0≤K by linarith),hK]
  have root : 1≤Real.sqrt ((1/64:ℝ)*K) := by
    have a : (1:ℝ)≤(1/64:ℝ)*K := by linarith
    simpa using Real.sqrt_le_sqrt a
  have pi1 : 1≤Real.pi := by linarith [Real.pi_gt_three]
  have invRoot : (1+E)/Real.sqrt ((1/64:ℝ)*K) ≤ 1+E := by
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left root (show 0≤1+E by linarith)]
  let U := 1+(2+E)/Real.pi
  have U0 : 0≤U := by dsimp [U]; positivity
  have Ule : U≤4*E := by
    have pp : (2+E)/Real.pi ≤ 2+E := by
      apply (div_le_iff₀ Real.pi_pos).mpr
      nlinarith only [mul_le_mul_of_nonneg_left pi1 (show 0≤2+E by linarith)]
    dsimp [U]; linarith
  let N := 4+(1/64:ℝ)*K*E+(1+E)/Real.sqrt ((1/64:ℝ)*K)
  have n0 : 0≤N := by dsimp [N]; positivity
  have pn : N/Real.pi≤N := by
    apply (div_le_iff₀ Real.pi_pos).mpr
    nlinarith only [mul_le_mul_of_nonneg_left pi1 n0]
  have eLe : E≤K*E := by nlinarith only [mul_nonneg (show 0≤K-1 by linarith) e0]
  have nk : N≤7*K*E := by dsimp [N]; linarith
  have uk : U*(1+K)≤8*K*E := by
    have z := mul_le_mul_of_nonneg_right Ule (show 0≤1+K by linarith)
    nlinarith only [z,eLe]
  have eq : k*(markIncrementConstant k K (1/64)) = 1/2+N/Real.pi+21*U+4*(U*(1+K)) := by
    have hE : Real.exp ((1/64:ℝ)*K/2)=E := by dsimp [E]; congr 1; ring
    unfold markIncrementConstant
    dsimp only
    rw [hE]
    dsimp [N,U]
    field_simp <;> ring
  apply (le_div_iff₀ hk).mpr
  rw [mul_comm,eq]
  change _ ≤ 100*K*E
  have e2 : 2*E≤K*E := by nlinarith only [mul_nonneg (show 0≤K-2 by linarith) e0]
  nlinarith only [pn,nk,uk,Ule,e2,ke]

/-- The extra square root of the number of exceptional ranks is absorbed
by the logarithm when K is the double logarithm of the Poisson mean. -/
theorem bandwidth_variance_remainder {k K : ℝ} (hk : 0<Real.log k)
    (hK : K=Real.log (Real.log k)) (hlarge : 128≤K) :
    K^2*Real.exp (K/128) ≤ Real.sqrt (Real.log k) := by
  have hpow : K^2 ≤ Real.exp (3*K/8) := by
    have h3 := Real.pow_div_factorial_le_exp (3*K/8) (show 0≤3*K/8 by linarith) 3
    norm_num [Nat.factorial] at h3
    nlinarith only [h3,mul_nonneg (show 0≤K-128 by linarith) (sq_nonneg K),hlarge,sq_nonneg K]
  have root : Real.sqrt (Real.log k)=Real.exp (K/2) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hk,← hK]
    congr 1
    ring
  rw [root]
  calc
    _ ≤ Real.exp (3*K/8)*Real.exp (K/128) := mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ ≤ _ := by rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith

end CriticalSliced.Sampling

namespace CriticalSliced.Sampling
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

private lemma bias_bandwidth {k K η J : ℝ} (hJ : 0≤J) (hk : 1≤k) (hlog : 1≤Real.log k)
    (hK : K=Real.log (Real.log k)) (hlarge : 128≤K) (hη : 0<η) (hη1 : η≤1/16) :
    (128/Real.sqrt η)*J*((1+Real.sqrt (Real.log k))/Real.sqrt (k*K) + 2*(K*Real.exp (2*η*K))/Real.sqrt k)
      ≤ (512/Real.sqrt η)*J*Real.sqrt (Real.log k/(k*K)) := by
  have hk0 : 0<k := by linarith
  have hK0 : 0<K := by linarith
  have hL : 0<Real.log k := by linarith
  have h := PoissonBlock.bandwidth_remainder hL hK hlarge hη1
  rw [Real.sqrt_div hL.le,Real.sqrt_mul hk0.le]
  let L := Real.sqrt (Real.log k)
  let a := Real.sqrt k
  let b := Real.sqrt K
  let c := 128/Real.sqrt η
  let A := K*Real.exp (2*η*K)
  have L1 : 1≤L := by simpa [L] using Real.sqrt_le_sqrt hlog
  have a0 : 0<a := Real.sqrt_pos.mpr hk0
  have b0 : 0<b := Real.sqrt_pos.mpr hK0
  have c0 : 0≤c := by dsimp [c]; positivity
  have bg : A/a ≤ L/(a*b) := by
    apply (div_le_div_iff₀ a0 (mul_pos a0 b0)).mpr
    change A*b≤L at h
    nlinarith only [mul_le_mul_of_nonneg_right h a0.le]
  have sm : (1+L)/(a*b) ≤ (2*L)/(a*b) := div_le_div_of_nonneg_right (by linarith) (mul_pos a0 b0).le
  have coeff : 512/Real.sqrt η=4*c := by dsimp [c]; ring
  rw [coeff]
  change c*J*((1+L)/(a*b)+2*A/a) ≤ (4*c)*J*(L/(a*b))
  have bnd : (1+L)/(a*b)+2*A/a ≤ 4*(L/(a*b)) := by
    rw [mul_div_assoc 2 L] at sm
    rw [mul_div_assoc 2 A]
    linarith only [bg,sm]
  nlinarith only [mul_le_mul_of_nonneg_left bnd (mul_nonneg c0 hJ)]

private lemma variance_bandwidth {k K : ℝ} (hk : 0<k) (hlog : 0<Real.log k)
    (hK : K=Real.log (Real.log k)) (hlarge : 128≤K) (H : ℕ) (hH : (H:ℝ)≤6*(K+2)+1) :
    Real.sqrt (2*(1+((H:ℝ)+6))*k)*markIncrementConstant k K (1/64) ≤
      800*Real.sqrt (Real.log k/(k*K)) := by
  have K0 : 0<K := by linarith
  have hn : 2*(1+((H:ℝ)+6))≤64*K := by linarith
  have c0 : 0 ≤ markIncrementConstant k K (1/64) := (abs_nonneg _).trans
    ((PoissonBlock.positivePartEstimate_add_one 0 0 hk (by linarith : 1≤K) (by norm_num : (0:ℝ)<1/64)).1)
  have ma := markIncrement_large hk hlarge
  have a := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hn hk.le)
  have bb := mul_le_mul a ma c0 (Real.sqrt_nonneg _)
  have endpt := bandwidth_variance_remainder hlog hK hlarge
  apply bb.trans
  rw [Real.sqrt_mul (mul_nonneg (by norm_num : (0:ℝ)≤64) K0.le),Real.sqrt_mul (by norm_num : (0:ℝ)≤64),
    Real.sqrt_div hlog.le, Real.sqrt_mul hk.le]
  norm_num
  have v0 := Real.sqrt_pos.mpr hk
  have b0 := Real.sqrt_pos.mpr K0
  have vs := Real.sq_sqrt hk.le
  have bs := Real.sq_sqrt K0.le
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right endpt hk.le,vs,bs,
    congrArg (fun x : ℝ => x*(K*Real.exp (K/128))*k) bs,
    congrArg (fun x : ℝ => x*K*Real.exp (K/128)*(Real.sqrt K)^2) vs]

/-- Single signed triangular contribution has the conjectured scalar critical risk
at the explicit deterministic tuning K = log(log(k)), uniformly in both population laws. -/
theorem halfEstimator_critical_risk (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p J K : ℝ} (k : ℝ≥0) (hp : 1<p) (hJ : 0<J) (hk : (1:ℝ)≤k) (hlog : 1≤Real.log k)
    (hK : K=Real.log (Real.log k)) (hlarge : 128≤K)
    (hm : (∫⁻ t, (ENNReal.ofReal |t|)^(2*p) ∂ν)≤ENNReal.ofReal (J^2)) :
    let W := 2^(p-1)/(p-1)
    (∫⁻ z, ENNReal.ofReal |halfEstimator p k K (1/64) z-halfPopulation p μ ν|
       ∂(poissonSample k μ).prod (poissonSample k ν)) ≤
       ENNReal.ofReal (((800*(W/p)+(512/Real.sqrt (1/64))*W)*J)*Real.sqrt (Real.log k/((k:ℝ)*K))) := by
  intro W
  let ρ := (poissonSample k μ).prod (poissonSample k ν)
  let T := halfEstimator p k K (1/64)
  let R := Real.sqrt (Real.log k/((k:ℝ)*K))
  let C := markIncrementConstant k K (1/64)
  let H : ℕ := ⌈6*(K+2)⌉₊
  have hh : 6*(K+2)≤(H:ℝ) := Nat.le_ceil _
  have hmax : (H:ℝ)≤6*(K+2)+1 := (Nat.ceil_lt_add_one (by linarith : 0≤6*(K+2))).le
  have hk0 : (0:ℝ)<k := by linarith
  have hK1 : 1≤K := by linarith
  have η0 : (0:ℝ)<1/64 := by norm_num
  have hk' : 0<k := hk0
  have p0 : 0<p := by linarith
  have W0 : 0≤W := div_nonneg (Real.rpow_nonneg (by norm_num) _) (by linarith)
  have c0 : 0≤C := (abs_nonneg _).trans ((PoissonBlock.positivePartEstimate_add_one 0 0 hk0 hK1 η0).1)
  have cs : ENNReal.ofReal (C*W/p) = markScale p k K (1/64) := by
    rw [ENNReal.ofReal_div_of_pos p0,ENNReal.ofReal_mul c0]; rfl
  have hT : MemLp T 2 ρ := halfEstimator_memLp_two μ ν k hp hk' (by linarith) η0 (hm.trans_lt ENNReal.ofReal_lt_top)
  have vb := halfEstimator_variance μ ν k hp hk' hK1 η0 H hh (hm.trans_lt ENNReal.ofReal_lt_top)
  have orig : evariance T ρ ≤ ENNReal.ofReal (2*(C*W/p)^2*(1+((H:ℝ)+6))*((k:ℝ)*(J^2))) := by
    apply vb.trans
    have sc := mul_le_mul_of_nonneg_left hm (show 0≤(k:ℝ≥0∞) from zero_le)
    have pr := mul_le_mul_of_nonneg_left sc (show 0≤2*markScale p k K (1/64)^2*(1+ENNReal.ofReal ((H:ℝ)+6)) from zero_le)
    apply pr.trans_eq
    simp (disch := positivity) only [ENNReal.ofReal_mul,ENNReal.ofReal_add,ENNReal.ofReal_one,ENNReal.ofReal_ofNat,
      ENNReal.ofReal_pow,ENNReal.ofReal_coe_nnreal,cs]
  have vReal : variance T ρ ≤ 2*(C*W/p)^2*(1+((H:ℝ)+6))*((k:ℝ)*(J^2)) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hT.ofReal_variance_eq.trans_le orig)
  have sqrtBound : Real.sqrt (variance T ρ) ≤ 800*(W/p)*J*R := by
    have h := Real.sqrt_le_sqrt vReal
    have e : 2*(C*W/p)^2*(1+((H:ℝ)+6))*((k:ℝ)*J^2) =
        (2*(1+((H:ℝ)+6))*(k:ℝ))*(C*(W/p)*J)^2 := by ring
    rw [e,Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity : 0≤C*(W/p)*J)] at h
    have v := variance_bandwidth hk0 (by linarith) hK hlarge H hmax
    change Real.sqrt _ * C ≤ 800*R at v
    nlinarith only [h,mul_le_mul_of_nonneg_right v (mul_nonneg (div_nonneg W0 p0.le) hJ.le)]
  have sd : (evariance T ρ)^(1/2:ℝ) ≤ ENNReal.ofReal (800*(W/p)*J*R) := by
    rw [← hT.ofReal_variance_eq,ENNReal.ofReal_rpow_of_nonneg (variance_nonneg _ _) (by norm_num : (0:ℝ)≤1/2),← Real.sqrt_eq_rpow]
    exact ENNReal.ofReal_le_ofReal sqrtBound
  have b := halfEstimator_bias μ ν k hp hJ hk hK1 η0 (by norm_num) hm
  have br := bias_bandwidth hJ.le hk hlog hK hlarge η0 (by norm_num)
  have bd : ENNReal.ofReal |(∫ z, T z ∂ρ)-halfPopulation p μ ν| ≤ ENNReal.ofReal (W*((512/Real.sqrt (1/64))*J*R)) := by
    apply b.trans
    rw [ENNReal.ofReal_mul W0]
    exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal br) zero_le
  apply (absolute_risk_of_bias_variance ρ hT (halfPopulation p μ ν)).trans
  apply (add_le_add sd bd).trans_eq
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  dsimp only [R]
  ring

end CriticalSliced.Sampling

namespace CriticalSliced.Sampling
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

private noncomputable def diagonalHinge (k K η : ℝ) (z : RandomSample ℝ×RandomSample ℝ) (y : ℝ) : ℝ :=
  PoissonBlock.positivePartEstimate k K η (sampleCount (Ioi y) z.1) (sampleCount (Ioi y) z.2)

private lemma measurable_diagonalHinge (k K η : ℝ) :
    Measurable (fun w : (RandomSample ℝ×RandomSample ℝ)×ℝ => diagonalHinge k K η w.1 w.2) := by
  have a : Measurable (fun w : (RandomSample ℝ×RandomSample ℝ)×ℝ => sampleCount (Ioi w.2) w.1.1) :=
    measurable_thresholdCount.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have b : Measurable (fun w : (RandomSample ℝ×RandomSample ℝ)×ℝ => sampleCount (Ioi w.2) w.1.2) :=
    measurable_thresholdCount.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  exact (measurable_of_countable (fun t : ℕ×ℕ => PoissonBlock.positivePartEstimate k K η t.1 t.2)).comp (a.prodMk b)

/-- One positive-part contribution on the positive half-line at the endpoint p = 1. -/
noncomputable def diagonalEstimator (k K η : ℝ) (z : RandomSample ℝ×RandomSample ℝ) : ℝ :=
  ∫ y in Ioi (0:ℝ), diagonalHinge k K η z y

lemma measurable_diagonalEstimator (k K η : ℝ) : Measurable (diagonalEstimator k K η) :=
  ((measurable_diagonalHinge k K η).stronglyMeasurable.integral_prod_right').measurable

noncomputable def diagonalPopulation (μ ν : Measure ℝ) : ℝ :=
  ∫ y in Ioi (0:ℝ), max (ν.real (Ioi y)-μ.real (Ioi y)) 0

private noncomputable def countDom (k K η : ℝ) := (4*(1+(2+Real.exp (η*K/2))/Real.pi)/k)*(1+K)

private lemma diagonal_dominating {k K η : ℝ} (hk : 0<k) (hK : 0<K) (hη : 0<η) (z : RandomSample ℝ×RandomSample ℝ) :
    (∫⁻ y in Ioi (0:ℝ), ‖diagonalHinge k K η z y‖ₑ) ≤ ENNReal.ofReal (countDom k K η)*positiveSampleMoment 1 z.2 := by
  have mY : Measurable (fun y : ℝ => (sampleCount (Ioi y) z.2 : ℝ≥0∞)) :=
    (measurable_of_countable (fun b : ℕ => (b:ℝ≥0∞))).comp (measurable_thresholdCount.comp (measurable_const.prodMk measurable_id))
  calc
    _ ≤ ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (countDom k K η)*(sampleCount (Ioi y) z.2:ℝ≥0∞) := by
      apply lintegral_mono
      intro y
      dsimp only
      simpa only [diagonalHinge,countDom,← ofReal_norm,Real.norm_eq_abs] using positivePart_count_dom (sampleCount (Ioi y) z.1) (sampleCount (Ioi y) z.2) hk hK hη
    _ = _ := by
      rw [lintegral_const_mul _ mY]
      have h := empirical_tail_layer z.2 (by norm_num : (0:ℝ)<1)
      simpa only [sub_self,Real.rpow_zero,ENNReal.ofReal_one,one_mul,div_one,positiveSampleMoment] using congrArg (fun w => ENNReal.ofReal (countDom k K η)*w) h

private lemma integrable_diagonal {k K η : ℝ} (hk : 0<k) (hK : 0<K) (hη : 0<η) (z : RandomSample ℝ×RandomSample ℝ) :
    Integrable (diagonalHinge k K η z) (volume.restrict (Ioi (0:ℝ))) := by
  refine ⟨((measurable_diagonalHinge k K η).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  exact (diagonal_dominating hk hK hη z).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.sum_lt_top.mpr (fun i _ => ENNReal.ofReal_lt_top)))

private lemma integrable_joint_diagonal (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {K η : ℝ} (k : ℝ≥0) (hk : 0<k) (hK : 0<K) (hη : 0<η)
    (hm : (∫⁻ t, (ENNReal.ofReal |t|)^(2*(1:ℝ)) ∂ν)<⊤) :
    Integrable (fun w : (RandomSample ℝ×RandomSample ℝ)×ℝ => diagonalHinge k K η w.1 w.2)
      (((poissonSample k μ).prod (poissonSample k ν)).prod (volume.restrict (Ioi 0))) := by
  let P := (poissonSample k μ).prod (poissonSample k ν)
  refine ⟨(measurable_diagonalHinge k K η).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm,lintegral_prod _ (measurable_diagonalHinge k K η).enorm.aemeasurable]
  apply (lintegral_mono (fun z => diagonal_dominating (show 0<(k:ℝ) from hk) hK hη z)).trans_lt
  rw [lintegral_const_mul _ (f:=fun z : RandomSample ℝ×RandomSample ℝ => positiveSampleMoment 1 z.2)
        ((measurable_positiveSampleMoment 1).comp measurable_snd)]
  apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
  have e : (∫⁻ z : RandomSample ℝ×RandomSample ℝ, positiveSampleMoment 1 z.2 ∂P) =
      ∫⁻ w, positiveSampleMoment 1 w ∂poissonSample k ν := measurePreserving_snd.lintegral_comp (measurable_positiveSampleMoment _)
  rw [e]
  simp only [positiveSampleMoment]
  rw [poissonSample_sum_lintegral ν k (fun t => ENNReal.ofReal ((max t 0)^(1:ℝ))) (by fun_prop)]
  exact ENNReal.mul_lt_top (by finiteness) (finite_pos_moment ν (by norm_num : (0:ℝ)≤1) hm)

private lemma diagonalPopulation_integrable (μ ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hm : (∫⁻ t, (ENNReal.ofReal |t|)^(2*(1:ℝ)) ∂ν)<⊤) :
    Integrable (fun y => max (ν.real (Ioi y)-μ.real (Ioi y)) 0) (volume.restrict (Ioi (0:ℝ))) := by
  have mg : Measurable (fun y => max (ν.real (Ioi y)-μ.real (Ioi y)) 0) :=
    (((measurable_tail ν).ennreal_toReal).sub ((measurable_tail μ).ennreal_toReal)).max measurable_const
  refine ⟨mg.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have b (y : ℝ) : ‖max (ν.real (Ioi y)-μ.real (Ioi y)) 0‖ₑ ≤ ν (Ioi y) := by
    rw [Real.enorm_of_nonneg (le_max_right _ _),← ENNReal.ofReal_toReal (measure_ne_top ν (Ioi y))]
    exact ENNReal.ofReal_le_ofReal (max_le (sub_le_self _ measureReal_nonneg) measureReal_nonneg)
  apply (lintegral_mono b).trans_lt
  have h := population_tail_layer ν (by norm_num : (0:ℝ)<1)
  simp only [sub_self,Real.rpow_zero,ENNReal.ofReal_one,one_mul,div_one] at h
  rw [h]
  exact finite_pos_moment ν (by norm_num : (0:ℝ)≤1) hm

/-- Bias at the endpoint p = 1 under the actual Poisson data, using the same
sample at every threshold and including atomic distributions. -/
theorem diagonalEstimator_bias (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {J K η : ℝ} (k : ℝ≥0) (hJ : 0<J) (hk : (1:ℝ)≤k) (hK : 1≤K) (hη : 0<η) (hη1 : η≤1)
    (hm : (∫⁻ t, (ENNReal.ofReal |t|)^(2*(1:ℝ)) ∂ν)≤ENNReal.ofReal (J^2)) :
    let P := (poissonSample k μ).prod (poissonSample k ν)
    ENNReal.ofReal |(∫ z, diagonalEstimator k K η z ∂P)-diagonalPopulation μ ν| ≤
      ENNReal.ofReal ((128/Real.sqrt η)*J*((1+Real.sqrt (Real.log k))/Real.sqrt ((k:ℝ)*K)+2*(K*Real.exp (2*η*K))/Real.sqrt k)) := by
  intro P
  have hk0 : 0<k := by exact_mod_cast (show (0:ℝ)<k by linarith)
  have hJnt := integrable_joint_diagonal μ ν k hk0 (by linarith : 0<K) hη (hm.trans_lt ENNReal.ofReal_lt_top)
  unfold diagonalEstimator diagonalPopulation
  rw [integral_integral_swap hJnt,← integral_sub hJnt.integral_prod_right (diagonalPopulation_integrable μ ν (hm.trans_lt ENNReal.ofReal_lt_top))]
  apply (abs_integral_lintegral _ _).trans
  let X (v : ℝ) := max v 0
  have mX : AEMeasurable X ν := (measurable_id.max measurable_const).aemeasurable
  have v := PoissonBlock.hingeBias_sup_moment_rate ν mX (ae_of_all _ fun t => le_max_right t 0)
    (by norm_num : (1:ℝ)≤1) hJ hk hK hη hη1 ((pos_moment_le ν (by norm_num : (0:ℝ)≤1)).trans hm)
  apply le_trans _ v
  apply setLIntegral_mono' measurableSet_Ioi
  intro y hy
  have cut : {v : ℝ | y<X v} = Ioi y := by ext t; simp [X,not_lt.mpr (show 0<y from hy).le]
  change ENNReal.ofReal (thresholdBias μ ν k K η y y) ≤ _
  rw [thresholdBias_eq μ ν k hk0]
  simp only [sub_self,Real.rpow_zero,ENNReal.ofReal_one,one_mul,cut,Real.toNNReal_coe]
  exact le_iSup (fun r : ℝ≥0 => ENNReal.ofReal (PoissonBlock.hingeBias k K η r (k*(ν (Ioi y)).toNNReal))) (k*(μ (Ioi y)).toNNReal)

end CriticalSliced.Sampling

namespace CriticalSliced.Sampling
open MeasureTheory ProbabilityTheory Set Finset
open scoped NNReal ENNReal

private lemma length_indicator (h : ℝ) :
    (∫⁻ y in Ioi (0:ℝ), if y<h then (1:ℝ≥0∞) else 0) = ENNReal.ofReal (max h 0) := by
  have b (y : ℝ) : (if y<h then (1:ℝ≥0∞) else 0) = (Measure.dirac h) (Ioi y) := by
    by_cases hy : y<h <;> simp [Measure.dirac_apply' _ measurableSet_Ioi,hy]
  simp_rw [b]
  have e := population_tail_layer (Measure.dirac h) (by norm_num : (0:ℝ)<1)
  simpa only [sub_self,Real.rpow_zero,ENNReal.ofReal_one,one_mul,div_one,Real.rpow_one,lintegral_dirac] using e

private lemma diagonal_diff_height {k K η a C : ℝ} (hk : 0<k) (hK : 0<K) (hη : 0<η)
    (z w : RandomSample ℝ×RandomSample ℝ)
    (bd : ∀ y, |diagonalHinge k K η z y-diagonalHinge k K η w y|≤C)
    (off : ∀ y, a≤y → diagonalHinge k K η z y=diagonalHinge k K η w y) :
    ENNReal.ofReal |diagonalEstimator k K η z-diagonalEstimator k K η w| ≤ ENNReal.ofReal C*ENNReal.ofReal (max a 0) := by
  rw [diagonalEstimator,diagonalEstimator,← integral_sub (integrable_diagonal hk hK hη z) (integrable_diagonal hk hK hη w)]
  apply (abs_integral_lintegral _ _).trans
  rw [← length_indicator,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro y
  dsimp only
  by_cases hy : y<a
  · simp only [if_pos hy,mul_one]; exact ENNReal.ofReal_le_ofReal (bd y)
  · simp only [if_neg hy,off y (le_of_not_gt hy),sub_self,abs_zero,ENNReal.ofReal_zero,mul_zero,le_refl]

private lemma diagonal_diff_left {k K η : ℝ} (hk : 0<k) (hK : 1≤K) (hη : 0<η) (a : ℝ) (z w : RandomSample ℝ) :
    ENNReal.ofReal |diagonalEstimator k K η (prependMark a z,w)-diagonalEstimator k K η (z,w)| ≤
       ENNReal.ofReal (markIncrementConstant k K η)*ENNReal.ofReal (max a 0) := by
  classical
  have ca (A B : ℕ) := (PoissonBlock.positivePartEstimate_add_one A B hk hK hη).1
  have c0 : 0 ≤ markIncrementConstant k K η := (abs_nonneg _).trans (ca 0 0)
  apply diagonal_diff_height hk (by linarith) hη
  · intro y
    simp only [diagonalHinge,sampleCount_prepend]
    split_ifs
    · exact ca _ _
    · simpa only [sub_self,abs_zero] using c0
  · intro y hy; simp only [diagonalHinge,sampleCount_prepend,Set.mem_Ioi,if_neg (not_lt_of_ge hy)]

private lemma diagonal_diff_right {k K η : ℝ} (hk : 0<k) (hK : 1≤K) (hη : 0<η) (a : ℝ) (z w : RandomSample ℝ) :
    ENNReal.ofReal |diagonalEstimator k K η (z,prependMark a w)-diagonalEstimator k K η (z,w)| ≤
       ENNReal.ofReal (markIncrementConstant k K η)*ENNReal.ofReal (max a 0) := by
  classical
  have ca (A B : ℕ) := (PoissonBlock.positivePartEstimate_add_one A B hk hK hη).2
  have c0 : 0 ≤ markIncrementConstant k K η := (abs_nonneg _).trans (ca 0 0)
  apply diagonal_diff_height hk (by linarith) hη
  · intro y
    simp only [diagonalHinge,sampleCount_prepend]
    split_ifs
    · exact ca _ _
    · simpa only [sub_self,abs_zero] using c0
  · intro y hy; simp only [diagonalHinge,sampleCount_prepend,Set.mem_Ioi,if_neg (not_lt_of_ge hy)]

private lemma diagonal_count_congr (k K η : ℝ) (z w : RandomSample ℝ×RandomSample ℝ)
    (a : ∀ t : ℝ, sampleCount (Ioi t) z.1=sampleCount (Ioi t) w.1)
    (b : ∀ t : ℝ, sampleCount (Ioi t) z.2=sampleCount (Ioi t) w.2) :
    diagonalEstimator k K η z=diagonalEstimator k K η w := by
  unfold diagonalEstimator diagonalHinge
  simp_rw [a,b]

private lemma diagonal_square {a u C : ℝ}
    (h : ENNReal.ofReal |u|≤ENNReal.ofReal C*ENNReal.ofReal (max a 0)) :
    ENNReal.ofReal (u^2) ≤ (ENNReal.ofReal C)^2*ENNReal.ofReal ((max a 0)^(2:ℝ)) := by
  have hs := pow_le_pow_left' h 2
  simpa only [mul_pow,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs,← ENNReal.ofReal_pow (le_max_right a 0),Real.rpow_two] using hs

/-- At p = 1 either input obeys the same pathwise empirical quadratic-moment bound. -/
theorem diagonal_deletion_bounds {k K η : ℝ} (hk : 0<k) (hK : 1≤K) (hη : 0<η) (z w : RandomSample ℝ) :
    deletionEnergy (fun x => diagonalEstimator k K η (x,w)) z ≤
      (ENNReal.ofReal (markIncrementConstant k K η))^2*positiveSampleMoment 2 z ∧
    deletionEnergy (fun y => diagonalEstimator k K η (z,y)) w ≤
      (ENNReal.ofReal (markIncrementConstant k K η))^2*positiveSampleMoment 2 w := by
  constructor
  · rcases z with ⟨m,X⟩
    cases m with
    | zero => simp [deletionEnergy,positiveSampleMoment]
    | succ m =>
      rw [positiveSampleMoment,Finset.mul_sum]
      apply sum_le_sum
      intro i _
      have eq := diagonal_count_congr k K η (prependMark (X i) ⟨m,delTuple X i⟩,w) (⟨m+1,X⟩,w)
        (restore_count X i) (fun _ => rfl)
      have h := diagonal_diff_left hk hK hη (X i) ⟨m,delTuple X i⟩ w
      rw [eq] at h
      exact diagonal_square h
  · rcases w with ⟨m,Y⟩
    cases m with
    | zero => simp [deletionEnergy,positiveSampleMoment]
    | succ m =>
      rw [positiveSampleMoment,Finset.mul_sum]
      apply sum_le_sum
      intro i _
      have eq := diagonal_count_congr k K η (z,prependMark (Y i) ⟨m,delTuple Y i⟩) (z,⟨m+1,Y⟩)
        (fun _ => rfl) (restore_count Y i)
      have h := diagonal_diff_right hk hK hη (Y i) z ⟨m,delTuple Y i⟩
      rw [eq] at h
      exact diagonal_square h

private lemma diag_memLp_two (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {K η : ℝ} (k : ℝ≥0) (hk : 0<k) (hK : 0<K) (hη : 0<η)
    (hm : (∫⁻ t, (ENNReal.ofReal |t|)^(2*(1:ℝ)) ∂ν)<⊤) :
    MemLp (diagonalEstimator k K η) 2 ((poissonSample k μ).prod (poissonSample k ν)) := by
  let g (t : ℝ) := max t 0
  have mG : Measurable g := measurable_id.max measurable_const
  have gi (t : ℝ) : 0≤g t := le_max_right _ _
  have m2 := (pos_moment_le ν (by norm_num : (0:ℝ)≤1)).trans_lt hm
  have gm : (∫⁻ t, ENNReal.ofReal ((g t)^2) ∂ν)<⊤ := by simpa only [mul_one,Real.rpow_two,g] using m2
  let T := diagonalEstimator k K η
  let D := ENNReal.ofReal (countDom k K η)
  let P := (poissonSample k μ).prod (poissonSample k ν)
  have eq (w : RandomSample ℝ) : positiveSampleMoment 1 w = ENNReal.ofReal (sampleSum g w) := by
    simp only [positiveSampleMoment,sampleSum,g,Real.rpow_one,ENNReal.ofReal_sum_of_nonneg (fun _ _ => le_max_right _ _)]
  have point (z : RandomSample ℝ×RandomSample ℝ) : ENNReal.ofReal |T z| ≤ D*ENNReal.ofReal (sampleSum g z.2) := by
    have h := diagonal_dominating (show 0<(k:ℝ) from hk) hK hη z
    rw [eq] at h
    simpa only [T,diagonalEstimator,D,← ofReal_norm,Real.norm_eq_abs] using
      (enorm_integral_le_lintegral_enorm (μ := volume.restrict (Ioi (0:ℝ))) (diagonalHinge k K η z)).trans h
  have s0 (w : RandomSample ℝ) : 0 ≤ sampleSum g w := Finset.sum_nonneg (fun i _ => gi _)
  have point2 (z : RandomSample ℝ×RandomSample ℝ) : ENNReal.ofReal ((T z)^2) ≤ D^2*ENNReal.ofReal ((sampleSum g z.2)^2) := by
    simpa only [mul_pow,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs,← ENNReal.ofReal_pow (s0 _)] using pow_le_pow_left' (point z) 2
  have mt : Measurable T := measurable_diagonalEstimator _ _ _
  have mS : Measurable (fun w => ENNReal.ofReal ((sampleSum g w)^2)) := ENNReal.measurable_ofReal.comp ((measurable_sampleSum mG).pow_const _)
  have snd : (∫⁻ z : RandomSample ℝ×RandomSample ℝ, ENNReal.ofReal ((sampleSum g z.2)^2) ∂P) =
      ∫⁻ w, ENNReal.ofReal ((sampleSum g w)^2) ∂poissonSample k ν := measurePreserving_snd.lintegral_comp mS
  apply (memLp_two_iff_integrable_sq mt.aestronglyMeasurable).mpr
  refine ⟨(mt.pow_const _).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  change (∫⁻ z, ‖T z^2‖ₑ ∂P)<⊤
  simp only [Real.enorm_of_nonneg (sq_nonneg _)]
  apply (lintegral_mono point2).trans_lt
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),snd]
  exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ((poissonSample_sum_square ν k g mG).trans_lt
    (ENNReal.mul_lt_top (poisson_count_square_lt_top k) gm))

end CriticalSliced.Sampling

namespace CriticalSliced.Sampling
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

private lemma sample_moment_two (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : ℝ≥0) :
    (∫⁻ w, positiveSampleMoment 2 w ∂poissonSample k μ) ≤
      (k:ℝ≥0∞)*(∫⁻ t, (ENNReal.ofReal |t|)^(2*(1:ℝ)) ∂μ) := by
  unfold positiveSampleMoment
  rw [poissonSample_sum_lintegral μ k (fun t => ENNReal.ofReal ((max t 0)^(2:ℝ))) (by fun_prop)]
  apply mul_le_mul_of_nonneg_left _ zero_le
  simpa only [mul_one] using pos_moment_le μ (by norm_num : (0:ℝ)≤1)

/-- Full unconditional variance bound at the Wasserstein-1 endpoint for the signed
positive-half-line estimator, under two independent finite-second-moment laws. -/
theorem diagonalEstimator_variance (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {K η : ℝ} (k : ℝ≥0) (hk : 0<k) (hK : 1≤K) (hη : 0<η)
    (hm : (∫⁻ t, (ENNReal.ofReal |t|)^(2*(1:ℝ)) ∂ν)<⊤) :
    evariance (diagonalEstimator k K η) ((poissonSample k μ).prod (poissonSample k ν)) ≤
      2*(ENNReal.ofReal (markIncrementConstant k K η))^2*(k:ℝ≥0∞)*
       ((∫⁻ t, (ENNReal.ofReal |t|)^(2*(1:ℝ)) ∂ν)+(∫⁻ t, (ENNReal.ofReal |t|)^(2*(1:ℝ)) ∂μ)) := by
  let A := poissonSample k μ
  let B := poissonSample k ν
  let T := diagonalEstimator k K η
  let M := positiveSampleMoment 2
  let c := (ENNReal.ofReal (markIncrementConstant k K η))^2
  let J (ρ : Measure ℝ) := ∫⁻ t, (ENNReal.ofReal |t|)^(2*(1:ℝ)) ∂ρ
  have mT : Measurable T := measurable_diagonalEstimator _ _ _
  have hT : MemLp T 2 (A.prod B) := diag_memLp_two μ ν k hk (by linarith) hη hm
  have mM : Measurable M := measurable_positiveSampleMoment _
  have r (z : RandomSample ℝ) (n : ℕ) : tupleSymmetric (fun w : Fin n→ℝ => T (z,⟨n,w⟩)) :=
    fun σ y => diagonal_count_congr k K η _ _ (fun _ => rfl) (fun _ => count_perm y σ _)
  have l (w : RandomSample ℝ) (n : ℕ) : tupleSymmetric (fun z : Fin n→ℝ => T (⟨n,z⟩,w)) :=
    fun σ x => diagonal_count_congr k K η _ _ (fun _ => count_perm x σ _) (fun _ => rfl)
  have outer : (∫⁻ z, evariance (fun w => T (z,w)) B ∂A) ≤ 2*(c*((k:ℝ≥0∞)*J ν)) := by
    calc
      _ ≤ ∫⁻ _ : RandomSample ℝ, 2*(c*(∫⁻ w, M w ∂B)) ∂A := by
        apply lintegral_mono_ae
        filter_upwards [sections_memLp_two A B mT hT] with z hz
        apply (marked_poisson_deletion ν k hk _ (mT.comp (measurable_const.prodMk measurable_id)) hz (r z)).trans
        apply mul_le_mul_of_nonneg_left _ zero_le
        apply (lintegral_mono (fun w => (diagonal_deletion_bounds (show (0:ℝ)<k from hk) hK hη z w).2)).trans_eq
        exact lintegral_const_mul c mM
      _ ≤ _ := by simp only [lintegral_const,measure_univ,mul_one]; gcongr; exact sample_moment_two ν k
  have inner : (∫⁻ w, evariance (fun z => T (z,w)) A ∂B) ≤ 2*(c*((k:ℝ≥0∞)*J μ)) := by
    have hs := hT.comp_measurePreserving (Measure.measurePreserving_swap (μ:=B) (ν:=A))
    have ms : Measurable (fun w : RandomSample ℝ×RandomSample ℝ => T (w.2,w.1)) := mT.comp measurable_swap
    calc
      _ ≤ ∫⁻ _ : RandomSample ℝ, 2*(c*(∫⁻ z, M z ∂A)) ∂B := by
        apply lintegral_mono_ae
        filter_upwards [sections_memLp_two B A ms hs] with w hw
        apply (marked_poisson_deletion μ k hk _ (mT.comp (measurable_id.prodMk measurable_const)) hw (l w)).trans
        apply mul_le_mul_of_nonneg_left _ zero_le
        apply (lintegral_mono (fun z => (diagonal_deletion_bounds (show (0:ℝ)<k from hk) hK hη z w).1)).trans_eq
        exact lintegral_const_mul c mM
      _ ≤ _ := by simp only [lintegral_const,measure_univ,mul_one]; gcongr; exact sample_moment_two μ k
  apply (product_evariance_tensorization A B mT hT).trans
  apply (add_le_add outer inner).trans_eq
  change 2*(c*((k:ℝ≥0∞)*J ν))+2*(c*((k:ℝ≥0∞)*J μ)) = 2*c*(k:ℝ≥0∞)*(J ν+J μ)
  ring

end CriticalSliced.Sampling

namespace CriticalSliced.Sampling
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- Critical absolute-error rate for one actual signed Wasserstein-1 half-line estimate,
using a single pair of Poisson clouds and the full second-moment budget. -/
theorem diagonalEstimator_critical_risk (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {J K : ℝ} (k : ℝ≥0) (hJ : 0<J) (hk : (1:ℝ)≤k) (hlog : 1≤Real.log k)
    (hK : K=Real.log (Real.log k)) (hlarge : 128≤K)
    (hm : (∫⁻ t, (ENNReal.ofReal |t|)^(2*(1:ℝ)) ∂ν)+(∫⁻ t, (ENNReal.ofReal |t|)^(2*(1:ℝ)) ∂μ)≤ENNReal.ofReal (J^2)) :
    (∫⁻ z, ENNReal.ofReal |diagonalEstimator k K (1/64) z-diagonalPopulation μ ν|
      ∂(poissonSample k μ).prod (poissonSample k ν)) ≤
      ENNReal.ofReal (((800+512/Real.sqrt (1/64))*J)*Real.sqrt (Real.log k/((k:ℝ)*K))) := by
  let T := diagonalEstimator k K (1/64)
  let P := (poissonSample k μ).prod (poissonSample k ν)
  let C := markIncrementConstant k K (1/64)
  let R := Real.sqrt (Real.log k/((k:ℝ)*K))
  have hk0 : (0:ℝ)<k := by linarith
  have hk' : 0<k := hk0
  have K1 : 1≤K := by linarith
  have η0 : (0:ℝ)<1/64 := by norm_num
  have hν : (∫⁻ t, (ENNReal.ofReal |t|)^(2*(1:ℝ)) ∂ν)≤ENNReal.ofReal (J^2) := (le_self_add).trans hm
  have ht : MemLp T 2 P := diag_memLp_two μ ν k hk' (by linarith) η0 (hν.trans_lt ENNReal.ofReal_lt_top)
  have c0 : 0≤C := (abs_nonneg _).trans ((PoissonBlock.positivePartEstimate_add_one 0 0 hk0 K1 η0).1)
  have vb := diagonalEstimator_variance μ ν k hk' K1 η0 (hν.trans_lt ENNReal.ofReal_lt_top)
  have nv : variance T P ≤ 2*C^2*(k:ℝ)*J^2 := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    apply ht.ofReal_variance_eq.trans_le
    apply vb.trans
    apply (mul_le_mul_of_nonneg_left hm (show 0≤2*(ENNReal.ofReal C)^2*(k:ℝ≥0∞) from zero_le)).trans_eq
    simp (disch := positivity) only [ENNReal.ofReal_mul,ENNReal.ofReal_ofNat,ENNReal.ofReal_pow,ENNReal.ofReal_coe_nnreal]
  have sd : (evariance T P)^(1/2:ℝ) ≤ ENNReal.ofReal (800*J*R) := by
    rw [← ht.ofReal_variance_eq,ENNReal.ofReal_rpow_of_nonneg (variance_nonneg _ _) (by norm_num : (0:ℝ)≤1/2),← Real.sqrt_eq_rpow]
    apply ENNReal.ofReal_le_ofReal
    have v := Real.sqrt_le_sqrt nv
    rw [show 2*C^2*(k:ℝ)*J^2=2*(k:ℝ)*(C*J)^2 by ring,
      Real.sqrt_mul (by positivity),Real.sqrt_sq (mul_nonneg c0 hJ.le)] at v
    have b := variance_bandwidth hk0 (by linarith) hK hlarge 0 (by norm_num; linarith)
    have b0 : Real.sqrt (2*(k:ℝ))*C ≤ 800*R := by
      apply le_trans _ b
      apply mul_le_mul_of_nonneg_right _ c0
      apply Real.sqrt_le_sqrt
      push_cast
      linarith
    nlinarith only [v,mul_le_mul_of_nonneg_right b0 hJ.le]
  have b := diagonalEstimator_bias μ ν k hJ hk K1 η0 (by norm_num) hν
  have r := bias_bandwidth hJ.le hk hlog hK hlarge η0 (by norm_num)
  have bd : ENNReal.ofReal |(∫ z, T z ∂P)-diagonalPopulation μ ν| ≤ ENNReal.ofReal ((512/Real.sqrt (1/64))*J*R) :=
    b.trans (ENNReal.ofReal_le_ofReal r)
  apply (absolute_risk_of_bias_variance P ht (diagonalPopulation μ ν)).trans
  apply (add_le_add sd bd).trans_eq
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  dsimp only [R]
  ring

end CriticalSliced.Sampling

namespace CriticalSliced.Sampling
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

variable {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]

/-- Apply a scalar projection or other observable to every point, preserving the sample size. -/
def mapMarks (f : Ω→Λ) (z : RandomSample Ω) : RandomSample Λ := ⟨z.1,fun i => f (z.2 i)⟩

lemma measurable_mapMarks {f : Ω→Λ} (mf : Measurable f) : Measurable (mapMarks f) := by
  intro s hs
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  exact ((measurable_sampleMk n).comp (measurable_pi_lambda _ (fun i : Fin n => mf.comp (measurable_pi_apply i)))) hs

/-- Commutation of a projection with the entire Poisson sample experiment. -/
theorem map_poissonSample (μ : Measure Ω) [IsProbabilityMeasure μ] (k : ℝ≥0) {f : Ω→Λ} (mf : Measurable f) :
    (poissonSample k μ).map (mapMarks f) = poissonSample k (μ.map f) := by
  haveI : IsProbabilityMeasure (μ.map f) := Measure.isProbabilityMeasure_map mf.aemeasurable
  rw [poissonSample,Measure.map_sum (measurable_mapMarks mf).aemeasurable,poissonSample]
  congr 1
  funext n
  rw [Measure.map_smul,Measure.map_map (measurable_mapMarks mf) (measurable_sampleMk n)]
  have mT : Measurable (fun x : Fin n→Ω => fun i => f (x i)) := measurable_pi_lambda _ (fun i => mf.comp (measurable_pi_apply i))
  have pi := Measure.pi_map_pi (μ:=fun _ : Fin n => μ) (f:=fun _ => f) (fun _ => mf.aemeasurable)
  rw [← pi,Measure.map_map (measurable_sampleMk n) mT]
  rfl

/-- Coordinatewise prefix of any smaller deterministic length has the corresponding i.i.d. law. -/
theorem prefix_preserving (μ : Measure Ω) [IsProbabilityMeasure μ] {u n : ℕ} (h : u≤n) :
    MeasurePreserving (fun x : Fin n→Ω => fun i : Fin u => x (Fin.castLE h i))
      (Measure.pi (fun _ : Fin n => μ)) (Measure.pi (fun _ : Fin u => μ)) := by
  induction h with
  | refl => exact MeasurePreserving.id _
  | @step m h ih =>
    have drop : MeasurePreserving (fun x : Fin (m+1)→Ω => fun i : Fin m => x i.castSucc)
       (Measure.pi (fun _ : Fin (m+1) => μ)) (Measure.pi (fun _ : Fin m => μ)) := by
      have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => μ) (Fin.last m)
      have d := (measurePreserving_snd (μ := μ) (ν := Measure.pi (fun _ : Fin m => μ))).comp mp
      change MeasurePreserving (fun x : Fin (m+1)→Ω => fun i : Fin m => x ((Fin.last m).succAbove i)) _ _ at d
      simpa only [Fin.succAbove_last] using d
    exact ih.comp drop

/-- Extract a finite prefix on the good-count event. The empty sample is used outside that event. -/
def prefixSample {n : ℕ} (u : ℕ) (x : Fin n→Ω) : RandomSample Ω :=
  if h : u≤n then ⟨u,fun i => x (Fin.castLE h i)⟩ else ⟨0,Fin.elim0⟩

lemma measurable_prefixSample {n : ℕ} (u : ℕ) : Measurable (@prefixSample Ω n u) := by
  change Measurable (fun x : Fin n→Ω => prefixSample u x)
  by_cases h : u≤n
  · simpa only [prefixSample,dif_pos h,Function.comp_def] using (measurable_sampleMk u).comp
      (measurable_pi_lambda _ (fun i => measurable_pi_apply (X:=fun _ : Fin n => Ω) (Fin.castLE h i)))
  · simp only [prefixSample,dif_neg h]; exact measurable_const

/-- The complete two-cloud loss decomposes into ordinary fixed-size product experiments. -/
theorem lintegral_poisson_pair (μ : Measure Ω) (ν : Measure Λ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (k : ℝ≥0) (F : RandomSample Ω×RandomSample Λ→ℝ≥0∞) (mF : Measurable F) :
    (∫⁻ z, F z ∂(poissonSample k μ).prod (poissonSample k ν)) =
      ∑' c : ℕ×ℕ, (poissonMeasure k {c.1}*poissonMeasure k {c.2})*
        ∫⁻ z : (Fin c.1→Ω)×(Fin c.2→Λ), F (⟨c.1,z.1⟩,⟨c.2,z.2⟩)
          ∂(Measure.pi (fun _ => μ)).prod (Measure.pi (fun _ => ν)) := by
  unfold poissonSample
  rw [Measure.prod_sum,lintegral_sum_measure]
  apply tsum_congr
  intro c
  rw [Measure.prod_smul_left,Measure.prod_smul_right,lintegral_smul_measure,lintegral_smul_measure,
    Measure.map_prod_map _ _ (measurable_sampleMk c.1) (measurable_sampleMk c.2),
    lintegral_map mF ((measurable_sampleMk c.1).prodMap (measurable_sampleMk c.2))]
  simp [smul_eq_mul,mul_assoc,Prod.map]

/-- The good-event loss on actual prefixes of fixed i.i.d. samples is at most
the loss of the whole Poisson experiment, for any nonnegative measurable loss. -/
theorem prefix_good_event_loss (μ : Measure Ω) (ν : Measure Λ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (k : ℝ≥0) (n m : ℕ) (F : RandomSample Ω×RandomSample Λ→ℝ≥0∞) (mF : Measurable F) :
    let π := (poissonMeasure k).prod (poissonMeasure k)
    let G := {c : ℕ×ℕ | c.1 ≤ n ∧ c.2 ≤ m}
    (∫⁻ z : (Fin n→Ω)×(Fin m→Λ), ∫⁻ c in G, F (prefixSample c.1 z.1,prefixSample c.2 z.2) ∂π
       ∂(Measure.pi (fun _ => μ)).prod (Measure.pi (fun _ => ν))) ≤
      ∫⁻ z, F z ∂(poissonSample k μ).prod (poissonSample k ν) := by
  intro π G
  let P := (Measure.pi (fun _ : Fin n => μ)).prod (Measure.pi (fun _ : Fin m => ν))
  let T (c : ℕ×ℕ) (z : (Fin n→Ω)×(Fin m→Λ)) := F (prefixSample c.1 z.1,prefixSample c.2 z.2)
  have mT (c : ℕ×ℕ) : Measurable (T c) := mF.comp ((measurable_prefixSample c.1).prodMap (measurable_prefixSample c.2))
  have pm (c : ℕ×ℕ) : π {c} = poissonMeasure k {c.1}*poissonMeasure k {c.2} := by
    rcases c with ⟨a,b⟩; rw [← singleton_prod_singleton,Measure.prod_prod]
  change (∫⁻ z, ∫⁻ c, T c z ∂π.restrict G ∂P) ≤ _
  simp_rw [lintegral_countable' (μ:=π.restrict G)]
  rw [lintegral_tsum (f:=fun c z => T c z*(π.restrict G) {c}) (fun c => ((mT c).mul measurable_const).aemeasurable), lintegral_poisson_pair μ ν k F mF]
  apply ENNReal.tsum_le_tsum
  intro c
  rw [lintegral_mul_const _ (mT c),Measure.restrict_apply (measurableSet_singleton c)]
  by_cases hc : c∈G
  · have sub : {c}∩G={c} := inter_eq_left.mpr (singleton_subset_iff.mpr hc)
    rw [sub,pm,mul_comm]
    apply mul_le_mul_of_nonneg_left _ zero_le
    let g (w : (Fin c.1→Ω)×(Fin c.2→Λ)) := F (⟨c.1,w.1⟩,⟨c.2,w.2⟩)
    have mg : Measurable g := mF.comp ((measurable_sampleMk c.1).prodMap (measurable_sampleMk c.2))
    have mp := (prefix_preserving μ hc.1).prod (prefix_preserving ν hc.2)
    apply le_of_eq
    simpa only [T,prefixSample,dif_pos hc.1,dif_pos hc.2,g,Prod.map] using mp.lintegral_comp mg
  · have dis : {c}∩G=∅ := by ext a; simp [hc]
    rw [dis,measure_empty,mul_zero]; exact zero_le

end CriticalSliced.Sampling

namespace CriticalSliced.Sampling
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- Reflected population, used to put the negative half-line on the positive radial domain. -/
noncomputable def reflected (μ : Measure ℝ) : Measure ℝ := μ.map (fun t => -t)

instance reflected_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] : IsProbabilityMeasure (reflected μ) :=
  Measure.isProbabilityMeasure_map measurable_neg.aemeasurable

lemma reflected_moment (μ : Measure ℝ) (p : ℝ) :
    (∫⁻ t, (ENNReal.ofReal |t|)^p ∂reflected μ) = ∫⁻ t, (ENNReal.ofReal |t|)^p ∂μ := by
  rw [reflected,lintegral_map (f:=fun t : ℝ => (ENNReal.ofReal |t|)^p) (by fun_prop) measurable_neg]
  simp

lemma tail_eq_one_sub_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    μ.real (Ioi t)=1-μ.real (Iic t) := by
  simpa only [compl_Iic] using probReal_compl_eq_one_sub (μ:=μ) (measurableSet_Iic (a:=t))

/-- At Lebesgue-almost every threshold the reflected strict upper tail equals the
original closed lower tail at its negative, even when the population has atoms. -/
lemma reflected_tail_ae (μ : Measure ℝ) :
    (fun y : ℝ => (reflected μ).real (Ioi y)) =ᵐ[volume] fun y => μ.real (Iic (-y)) := by
  have eq := meas_le_ae_eq_meas_lt μ (volume : Measure ℝ) (fun t : ℝ => -t)
  filter_upwards [eq] with y hy
  rw [reflected,map_measureReal_apply measurable_neg measurableSet_Ioi]
  have lhs : {t : ℝ | y≤ -t}=Iic (-y) := by ext t; simp only [mem_setOf_eq,mem_Iic]; constructor <;> intro h <;> linarith
  have rhs : (fun t : ℝ => -t) ⁻¹' Ioi y = {t : ℝ | y < -t} := rfl
  change μ {t : ℝ | y ≤ -t}=μ {t : ℝ | y < -t} at hy
  rw [lhs] at hy
  simp only [measureReal_def,rhs,hy]

private lemma measurable_cdf_mass (μ : Measure ℝ) : Measurable (fun y : ℝ => μ.real (Iic y)) := by
  have m : Measurable (fun y : ℝ => μ (Iic y)) := (show Monotone (fun y : ℝ => μ (Iic y)) from
    fun _ _ h => measure_mono (Iic_subset_Iic.mpr h)).measurable
  exact m.ennreal_toReal

private lemma lintegral_split_reflect (f : ℝ→ℝ≥0∞) (mf : Measurable f) :
    (∫⁻ y, f y)=(∫⁻ y in Ioi (0:ℝ), f y)+(∫⁻ y in Ioi (0:ℝ), f (-y)) := by
  rw [← lintegral_add_compl f (measurableSet_Ioi (a:=(0:ℝ)))]
  congr 1
  rw [compl_Ioi]
  have ae : Iio (0:ℝ) =ᵐ[volume] Iic 0 := Iio_ae_eq_Iic
  rw [← Measure.restrict_congr_set ae,← lintegral_indicator measurableSet_Iio,← lintegral_indicator measurableSet_Ioi]
  have e := (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp (mf.indicator (measurableSet_Iio (a:=(0:ℝ))))
  apply e.symm.trans
  apply lintegral_congr
  intro y
  by_cases h : 0<y <;> simp [h,neg_lt_zero]

private lemma population_one_positive (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : (∫⁻ t, (ENNReal.ofReal |t|)^(2*(1:ℝ)) ∂ν)<⊤) :
    ENNReal.ofReal (diagonalPopulation μ ν) =
      ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (max (ν.real (Ioi y)-μ.real (Ioi y)) 0) := by
  exact ofReal_integral_eq_lintegral_ofReal (diagonalPopulation_integrable μ ν hm) (ae_of_all _ (fun y => le_max_right _ _))

/-- Exact reconstruction of the original one-dimensional Wasserstein-1 functional
as the sum of the four population half-line terms, including all atomic laws. -/
theorem transport_one_diag (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : (∫⁻ t, (ENNReal.ofReal |t|)^(2*(1:ℝ)) ∂μ)<⊤)
    (hν : (∫⁻ t, (ENNReal.ofReal |t|)^(2*(1:ℝ)) ∂ν)<⊤) :
    OMA.S_arxiv_2610_12740.transportPower 1 μ ν =
        (ENNReal.ofReal (diagonalPopulation μ ν)+ENNReal.ofReal (diagonalPopulation ν μ))+
        (ENNReal.ofReal (diagonalPopulation (reflected μ) (reflected ν))+ENNReal.ofReal (diagonalPopulation (reflected ν) (reflected μ))) := by
  have rμ := hμ; rw [← reflected_moment μ (2*(1:ℝ))] at rμ
  have rν := hν; rw [← reflected_moment ν (2*(1:ℝ))] at rν
  rw [TranLayer.transportPower_one_eq_cdf]
  let f (y : ℝ) := ENNReal.ofReal |μ.real (Iic y)-ν.real (Iic y)|
  have mf : Measurable f := ENNReal.measurable_ofReal.comp (((measurable_cdf_mass μ).sub (measurable_cdf_mass ν)).abs)
  change (∫⁻ y, f y)=_
  rw [lintegral_split_reflect f mf,population_one_positive μ ν hν,population_one_positive ν μ hμ,
    population_one_positive (reflected μ) (reflected ν) rν,population_one_positive (reflected ν) (reflected μ) rμ]
  have pair (x y : ℝ) : ENNReal.ofReal |x-y|=ENNReal.ofReal (max (x-y) 0)+ENNReal.ofReal (max (y-x) 0) := by
    rw [← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
    congr 1
    rcases le_total x y with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h),max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]; ring
  have mh (a b : Measure ℝ) : Measurable (fun y => ENNReal.ofReal (max (a.real (Ioi y)-b.real (Ioi y)) 0)) :=
    ENNReal.measurable_ofReal.comp ((((measurable_tail a).ennreal_toReal).sub ((measurable_tail b).ennreal_toReal)).max measurable_const)
  rw [← lintegral_add_left (mh ν μ),← lintegral_add_left (mh (reflected ν) (reflected μ))]
  congr 1
  · apply lintegral_congr
    intro y
    dsimp only [f]
    rw [tail_eq_one_sub_cdf ν y,tail_eq_one_sub_cdf μ y]
    rw [show 1-ν.real (Iic y)-(1-μ.real (Iic y))=μ.real (Iic y)-ν.real (Iic y) by ring,
      show 1-μ.real (Iic y)-(1-ν.real (Iic y))=ν.real (Iic y)-μ.real (Iic y) by ring]
    exact pair _ _
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae (s:=Ioi (0:ℝ)) (reflected_tail_ae μ),ae_restrict_of_ae (s:=Ioi (0:ℝ)) (reflected_tail_ae ν)] with y hy hz
    dsimp only [f] at hy hz ⊢
    rw [hy,hz,add_comm]
    exact pair _ _

end CriticalSliced.Sampling

namespace CriticalSliced.Sampling
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

private noncomputable def upperTerm (p : ℝ) (μ ν : Measure ℝ) (z : ℝ×ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (triangleKernel p z.swap) * ENNReal.ofReal (max (ν.real (Ioi z.2)-μ.real (Ioi z.1)) 0)

private lemma measurable_upperTerm (p : ℝ) (μ ν : Measure ℝ) : Measurable (upperTerm p μ ν) :=
  ((ENNReal.measurable_ofReal.comp (measurable_triangleKernel p)).comp measurable_swap).mul
    (ENNReal.measurable_ofReal.comp ((((measurable_tail ν).ennreal_toReal.comp measurable_snd).sub
      ((measurable_tail μ).ennreal_toReal.comp measurable_fst)).max measurable_const))

private lemma measurable_marginalHinge (p : ℝ) (μ ν : Measure ℝ) : Measurable (TranLayer.marginalHinge μ ν p) := by
  exact Measurable.ite (measurableSet_le measurable_fst measurable_snd)
    ((ENNReal.measurable_ofReal.comp ((measurable_snd.sub measurable_fst).pow_const _)).mul
     (ENNReal.measurable_ofReal.comp ((((measurable_cdf_mass μ).comp measurable_fst).sub
       ((measurable_cdf_mass ν).comp measurable_snd)).max measurable_const))) measurable_const

private lemma upperTerm_integral (μ ν : Measure ℝ) [IsProbabilityMeasure ν] {p : ℝ} (hp : 1<p)
    (hm : (∫⁻ t, (ENNReal.ofReal |t|)^(2*p) ∂ν)<⊤) :
    (∫⁻ z : ℝ×ℝ, upperTerm p μ ν z ∂(volume.prod volume)) = ENNReal.ofReal (halfPopulation p μ ν) := by
  let f (q : ℝ×ℝ) := triangleKernel p q*max (ν.real (Ioi q.1)-μ.real (Ioi q.2)) 0
  have f0 (q : ℝ×ℝ) : 0≤f q := mul_nonneg (triangleKernel_nonneg p q) (le_max_right _ _)
  have eq (q : ℝ×ℝ) : ENNReal.ofReal (f q) = upperTerm p μ ν q.swap := ENNReal.ofReal_mul (triangleKernel_nonneg _ _)
  have off (y x : ℝ) (hy : ¬0<y) : upperTerm p μ ν (x,y)=0 := by
    have h : x∉Ioc (-y) y := by intro hx; have := hx.1; have := hx.2; linarith
    simp [upperTerm,triangleKernel,h]
  unfold halfPopulation
  change _ = ENNReal.ofReal (∫ q, f q ∂halfPlane)
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_population_hinge μ ν hp hm) (ae_of_all _ f0)]
  change _ = ∫⁻ q, ENNReal.ofReal (f q) ∂halfPlane
  rw [lintegral_congr eq]
  rw [lintegral_prod_symm _ (measurable_upperTerm p μ ν).aemeasurable,halfPlane,
    lintegral_prod (fun q : ℝ×ℝ => upperTerm p μ ν q.swap) ((measurable_upperTerm p μ ν).comp measurable_swap).aemeasurable]
  rw [← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro y
  by_cases hy : 0<y
  · simp [hy]
  · simp [hy,off y _ hy]

private def flipPlane (z : ℝ×ℝ) : ℝ×ℝ := (-z.2,-z.1)

private lemma flipPlane_preserves :
    MeasurePreserving flipPlane ((volume : Measure ℝ).prod volume) (volume.prod volume) :=
  ((Measure.measurePreserving_neg (volume : Measure ℝ)).prod (Measure.measurePreserving_neg (volume : Measure ℝ))).comp Measure.measurePreserving_swap

private lemma reflected_tail_negative (μ : Measure ℝ) :
    ∀ᵐ x : ℝ ∂volume, (reflected μ).real (Ioi (-x))=μ.real (Iic x) := by
  have a := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae (reflected_tail_ae μ)
  simpa only [Function.comp_def,neg_neg] using a

private lemma upper_split_ae (p : ℝ) (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∀ᵐ z : ℝ×ℝ ∂(volume.prod volume), TranLayer.marginalHinge μ ν p z =
       upperTerm p μ ν z + upperTerm p (reflected ν) (reflected μ) (flipPlane z) := by
  have mn : MeasurableSet {z : ℝ×ℝ | z.1≠ -z.2} := (measurableSet_eq_fun measurable_fst measurable_snd.neg).compl
  have hn : ∀ᵐ z : ℝ×ℝ ∂(volume.prod volume), z.1≠ -z.2 := by
    apply (Measure.ae_prod_iff_ae_ae mn).mpr
    filter_upwards with x
    have ne : ∀ᵐ y : ℝ ∂volume, y≠ -x := by simp [ae_iff]
    filter_upwards [ne] with y hy
    exact fun e => hy (by linarith only [e])
  have mX := (Measure.quasiMeasurePreserving_fst (μ:=(volume : Measure ℝ)) (ν:=(volume : Measure ℝ))).ae (reflected_tail_negative μ)
  have mY := (Measure.quasiMeasurePreserving_snd (μ:=(volume : Measure ℝ)) (ν:=(volume : Measure ℝ))).ae (reflected_tail_negative ν)
  filter_upwards [hn,mX,mY] with ⟨x,y⟩ ne hμ hν
  change x≠ -y at ne
  change (reflected μ).real (Ioi (-x))=μ.real (Iic x) at hμ
  change (reflected ν).real (Ioi (-y))=ν.real (Iic y) at hν
  have hdiff : -x- -y=y-x := by ring
  unfold TranLayer.marginalHinge upperTerm triangleKernel flipPlane
  simp only [Prod.swap_prod_mk,Set.mem_Ioc,neg_neg,neg_le_neg_iff,hdiff,hμ,hν]
  by_cases xy : x≤y
  · by_cases a : -y<x
    · have an : ¬x< -y := not_lt.mpr a.le
      simp only [xy,if_true,a,and_self,an,false_and,if_false,ENNReal.ofReal_zero,zero_mul,add_zero]
      rw [tail_eq_one_sub_cdf μ x,tail_eq_one_sub_cdf ν y]
      rw [show 1-ν.real (Iic y)-(1-μ.real (Iic x))=μ.real (Iic x)-ν.real (Iic y) by ring]
    · have b : x< -y := lt_of_le_of_ne (le_of_not_gt a) ne
      simp [xy,a,b]
  · simp [xy]

private lemma one_hinge_split (p : ℝ) (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (∫⁻ z : ℝ×ℝ, TranLayer.marginalHinge μ ν p z ∂volume.prod volume) =
      (∫⁻ z : ℝ×ℝ, upperTerm p μ ν z ∂volume.prod volume)+
      (∫⁻ z : ℝ×ℝ, upperTerm p (reflected ν) (reflected μ) z ∂volume.prod volume) := by
  rw [lintegral_congr_ae (upper_split_ae p μ ν),lintegral_add_left (measurable_upperTerm p μ ν),
      flipPlane_preserves.lintegral_comp (measurable_upperTerm p (reflected ν) (reflected μ))]

/-- Exact reconstruction of the original infimum-over-couplings cost from the four
true radial triangles, for every real p>1 and finite critical moments. -/
theorem transport_triangles (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p : ℝ} (hp : 1<p) (hμ : (∫⁻ t, (ENNReal.ofReal |t|)^(2*p) ∂μ)<⊤)
    (hν : (∫⁻ t, (ENNReal.ofReal |t|)^(2*p) ∂ν)<⊤) :
    OMA.S_arxiv_2610_12740.transportPower p μ ν = ENNReal.ofReal (p*(p-1))*
      ((ENNReal.ofReal (halfPopulation p μ ν)+ENNReal.ofReal (halfPopulation p ν μ))+
       (ENNReal.ofReal (halfPopulation p (reflected μ) (reflected ν))+ENNReal.ofReal (halfPopulation p (reflected ν) (reflected μ)))) := by
  have rμ := hμ; rw [← reflected_moment μ (2*p)] at rμ
  have rν := hν; rw [← reflected_moment ν (2*p)] at rν
  rw [OMA.S_arxiv_2610_12740.transportPower_eq_marginalHinges μ ν hp,
    lintegral_add_left (measurable_marginalHinge p μ ν),one_hinge_split p μ ν,one_hinge_split p ν μ,
    upperTerm_integral μ ν hp hν,upperTerm_integral ν μ hp hμ,upperTerm_integral _ _ hp rμ,upperTerm_integral _ _ hp rν]
  ac_rfl

end CriticalSliced.Sampling

namespace CriticalSliced.Sampling
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

private noncomputable def linePartEst (p k K : ℝ) : RandomSample ℝ×RandomSample ℝ→ℝ :=
  if p=1 then diagonalEstimator k K (1/64) else halfEstimator p k K (1/64)

private noncomputable def linePartTruth (p : ℝ) (μ ν : Measure ℝ) : ℝ :=
  if p=1 then diagonalPopulation μ ν else halfPopulation p μ ν

private noncomputable def lineFactor (p : ℝ) : ℝ := if p=1 then 1 else p*(p-1)

private noncomputable def linePartConstant (p : ℝ) : ℝ :=
  let W := 2^(p-1)/(p-1)
  if p=1 then 800+512/Real.sqrt (1/64)
  else 800*(W/p)+(512/Real.sqrt (1/64))*W

private lemma lineFactor_nonneg {p : ℝ} (h : 1≤p) : 0 ≤ lineFactor p := by
  unfold lineFactor
  split_ifs <;> positivity

private lemma partTruth_nonneg (p : ℝ) (μ ν : Measure ℝ) : 0≤linePartTruth p μ ν := by
  unfold linePartTruth diagonalPopulation halfPopulation
  split_ifs
  · exact integral_nonneg (fun _ => le_max_right _ _)
  · exact integral_nonneg (fun q => mul_nonneg (triangleKernel_nonneg p q) (le_max_right _ _))

private lemma partConstant_pos {p : ℝ} (hp : 1≤p) : 0<linePartConstant p := by
  unfold linePartConstant
  dsimp only
  split_ifs with he
  · positivity
  · have p1 := lt_of_le_of_ne hp (Ne.symm he)
    have h : 0 < 2^(p-1)/(p-1) := div_pos (Real.rpow_pos_of_pos (by norm_num) _) (by linarith)
    positivity

private lemma measurable_linePartEst (p k K : ℝ) : Measurable (linePartEst p k K) := by
  unfold linePartEst
  split_ifs
  · exact measurable_diagonalEstimator _ _ _
  · exact measurable_halfEstimator _ _ _ _

private abbrev mirror (z : RandomSample ℝ) := mapMarks (fun x : ℝ => -x) z

private lemma mirror_preserving (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : ℝ≥0) :
    MeasurePreserving mirror (poissonSample k μ) (poissonSample k (reflected μ)) :=
  ⟨measurable_mapMarks measurable_neg,map_poissonSample μ k measurable_neg⟩

/-- Universal one-dimensional estimator of the original powered optimal transport cost
using the two actual clouds. The four signed components share their observations. -/
noncomputable def lineEstimator (p k K : ℝ) (z : RandomSample ℝ×RandomSample ℝ) : ℝ :=
  let S := linePartEst p k K
  lineFactor p*((S z+S z.swap)+(S (mirror z.1,mirror z.2)+S (mirror z.2,mirror z.1)))

theorem measurable_lineEstimator (p k K : ℝ) : Measurable (lineEstimator p k K) := by
  have m := measurable_linePartEst p k K
  have mm : Measurable mirror := measurable_mapMarks measurable_neg
  exact measurable_const.mul ((m.add (m.comp measurable_swap)).add
    ((m.comp (mm.prodMap mm)).add (m.comp ((mm.prodMap mm).comp measurable_swap))))

private noncomputable def scalarMoment (p : ℝ) (μ : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ t, (ENNReal.ofReal |t|)^(2*p) ∂μ

private lemma part_risk (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p J K : ℝ} (k : ℝ≥0) (hp : 1≤p) (hJ : 0<J) (hk : (1:ℝ)≤k) (hlog : 1≤Real.log k)
    (hK : K=Real.log (Real.log k)) (hlarge : 128≤K)
    (hm : scalarMoment p ν+scalarMoment p μ ≤ ENNReal.ofReal (J^2)) :
    (∫⁻ z, ENNReal.ofReal |linePartEst p k K z-linePartTruth p μ ν| ∂(poissonSample k μ).prod (poissonSample k ν)) ≤
      ENNReal.ofReal (linePartConstant p*J*Real.sqrt (Real.log k / ((k:ℝ)*K))) := by
  by_cases h : p=1
  · subst p
    simpa only [linePartEst,linePartTruth,linePartConstant,ite_true] using diagonalEstimator_critical_risk μ ν k hJ hk hlog hK hlarge hm
  · have hν := (show scalarMoment p ν ≤ scalarMoment p ν + scalarMoment p μ from le_self_add).trans hm
    simpa only [linePartEst,linePartTruth,linePartConstant,if_neg h] using
      halfEstimator_critical_risk μ ν k (lt_of_le_of_ne hp (Ne.symm h)) hJ hk hlog hK hlarge hν

private lemma cost_eq_four (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p : ℝ} (hp : 1≤p) (hμ : scalarMoment p μ<⊤) (hν : scalarMoment p ν<⊤) :
    (OMA.S_arxiv_2610_12740.transportPower p μ ν).toReal = lineFactor p*
      ((linePartTruth p μ ν+linePartTruth p ν μ)+(linePartTruth p (reflected μ) (reflected ν)+linePartTruth p (reflected ν) (reflected μ))) := by
  let T := linePartTruth p
  have h : OMA.S_arxiv_2610_12740.transportPower p μ ν =
      ENNReal.ofReal (lineFactor p)*((ENNReal.ofReal (T μ ν)+ENNReal.ofReal (T ν μ))+
      (ENNReal.ofReal (T (reflected μ) (reflected ν))+ENNReal.ofReal (T (reflected ν) (reflected μ)))) := by
    by_cases he : p=1
    · subst p
      simpa only [lineFactor,T,linePartTruth,ite_true,ENNReal.ofReal_one,one_mul] using transport_one_diag μ ν hμ hν
    · simpa only [lineFactor,T,linePartTruth,if_neg he] using transport_triangles μ ν (lt_of_le_of_ne hp (Ne.symm he)) hμ hν
  have nT : ∀ a b, 0≤T a b := partTruth_nonneg p
  have add (a b c d : Measure ℝ) : ENNReal.ofReal (T a b)+ENNReal.ofReal (T c d) = ENNReal.ofReal (T a b+T c d) :=
    (ENNReal.ofReal_add (nT _ _) (nT _ _)).symm
  rw [add,add,← ENNReal.ofReal_add (add_nonneg (nT _ _) (nT _ _)) (add_nonneg (nT _ _) (nT _ _)),
    ← ENNReal.ofReal_mul (lineFactor_nonneg hp)] at h
  rw [h,ENNReal.toReal_ofReal (mul_nonneg (lineFactor_nonneg hp) (add_nonneg (add_nonneg (nT _ _) (nT _ _)) (add_nonneg (nT _ _) (nT _ _))))]

/-- The sharp scalar risk for the whole powered Wasserstein cost, simultaneously
for p = 1 and p > 1. No splitting of the data between terms is needed. -/
theorem lineEstimator_critical_risk (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p J K : ℝ} (k : ℝ≥0) (hp : 1≤p) (hJ : 0<J) (hk : (1:ℝ)≤k) (hlog : 1≤Real.log k)
    (hK : K=Real.log (Real.log k)) (hlarge : 128≤K)
    (hm : scalarMoment p ν+scalarMoment p μ ≤ ENNReal.ofReal (J^2)) :
    (∫⁻ z, ENNReal.ofReal |lineEstimator p k K z-(OMA.S_arxiv_2610_12740.transportPower p μ ν).toReal|
       ∂(poissonSample k μ).prod (poissonSample k ν)) ≤
    ENNReal.ofReal ((4*lineFactor p*linePartConstant p)*J*Real.sqrt (Real.log k/((k:ℝ)*K))) := by
  let S := linePartEst p k K
  let P := (poissonSample k μ).prod (poissonSample k ν)
  let PR := (poissonSample k (reflected μ)).prod (poissonSample k (reflected ν))
  let L (a b : Measure ℝ) (z : RandomSample ℝ×RandomSample ℝ) := ENNReal.ofReal |S z-linePartTruth p a b|
  have mL (a b : Measure ℝ) : Measurable (L a b) := ENNReal.measurable_ofReal.comp (((measurable_linePartEst p k K).sub_const _).abs)
  let r (z : RandomSample ℝ×RandomSample ℝ) := (mirror z.1,mirror z.2)
  have mp : MeasurePreserving r P PR := (mirror_preserving μ k).prod (mirror_preserving ν k)
  let Q := ENNReal.ofReal (linePartConstant p*J*Real.sqrt (Real.log k/((k:ℝ)*K)))
  let A := L μ ν
  let B (z : RandomSample ℝ×RandomSample ℝ) := L ν μ z.swap
  let C (z : RandomSample ℝ×RandomSample ℝ) := L (reflected μ) (reflected ν) (r z)
  let D (z : RandomSample ℝ×RandomSample ℝ) := L (reflected ν) (reflected μ) (r z).swap
  have n0 := lineFactor_nonneg hp
  have hν : scalarMoment p ν < ⊤ := (le_self_add.trans hm).trans_lt ENNReal.ofReal_lt_top
  have hμ : scalarMoment p μ < ⊤ := ((show scalarMoment p μ ≤ scalarMoment p ν+scalarMoment p μ from le_add_self).trans hm).trans_lt ENNReal.ofReal_lt_top
  have swapped : scalarMoment p μ+scalarMoment p ν ≤ ENNReal.ofReal (J^2) := by rwa [add_comm]
  have rν : scalarMoment p (reflected ν)=scalarMoment p ν := reflected_moment ν _
  have rμ : scalarMoment p (reflected μ)=scalarMoment p μ := reflected_moment μ _
  have a : (∫⁻ z, A z ∂P)≤Q := part_risk μ ν k hp hJ hk hlog hK hlarge hm
  have b : (∫⁻ z, B z ∂P)≤Q := (Measure.measurePreserving_swap.lintegral_comp (mL ν μ)).le.trans (part_risk ν μ k hp hJ hk hlog hK hlarge swapped)
  have c : (∫⁻ z, C z ∂P)≤Q := (mp.lintegral_comp (mL _ _)).le.trans (part_risk _ _ k hp hJ hk hlog hK hlarge (by rwa [rν,rμ]))
  have d : (∫⁻ z, D z ∂P)≤Q := ((Measure.measurePreserving_swap.comp mp).lintegral_comp (mL _ _)).le.trans
    (part_risk _ _ k hp hJ hk hlog hK hlarge (by rwa [rν,rμ]))
  have mmA : Measurable A := mL _ _
  have mmB : Measurable B := (mL _ _).comp measurable_swap
  have mmC : Measurable C := (mL _ _).comp mp.measurable
  have point (z : RandomSample ℝ×RandomSample ℝ) : ENNReal.ofReal |lineEstimator p k K z-(OMA.S_arxiv_2610_12740.transportPower p μ ν).toReal| ≤
      ENNReal.ofReal (lineFactor p)*((A z+B z)+(C z+D z)) := by
    rw [cost_eq_four μ ν hp hμ hν,lineEstimator,← mul_sub,abs_mul,abs_of_nonneg n0,ENNReal.ofReal_mul n0]
    apply mul_le_mul_of_nonneg_left _ zero_le
    let e₁ := S z-linePartTruth p μ ν
    let e₂ := S z.swap-linePartTruth p ν μ
    let e₃ := S (r z)-linePartTruth p (reflected μ) (reflected ν)
    let e₄ := S (r z).swap-linePartTruth p (reflected ν) (reflected μ)
    have tr : |(e₁+e₂)+(e₃+e₄)|≤(|e₁|+|e₂|)+(|e₃|+|e₄|) :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
    have hdiff :
        (S z+S z.swap+(S (r z)+S (r z).swap))-((linePartTruth p μ ν+linePartTruth p ν μ)+
        (linePartTruth p (reflected μ) (reflected ν)+linePartTruth p (reflected ν) (reflected μ))) =
         (e₁+e₂)+(e₃+e₄) := by dsimp [e₁,e₂,e₃,e₄]; ring
    change ENNReal.ofReal |(S z+S z.swap+(S (r z)+S (r z).swap))-_| ≤ _
    rw [hdiff]
    apply (ENNReal.ofReal_le_ofReal tr).trans_eq
    simp only [ENNReal.ofReal_add (add_nonneg (abs_nonneg _) (abs_nonneg _)) (add_nonneg (abs_nonneg _) (abs_nonneg _)),ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    rfl
  apply (lintegral_mono point).trans
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left (f:=fun z => A z+B z) (g:=fun z => C z+D z) (mmA.add mmB),lintegral_add_left (f:=A) (g:=B) mmA,lintegral_add_left (f:=C) (g:=D) mmC]
  apply (mul_le_mul_of_nonneg_left (add_le_add (add_le_add a b) (add_le_add c d)) zero_le).trans_eq
  dsimp only [Q]
  have nQ : 0≤linePartConstant p*J*Real.sqrt (Real.log k/((k:ℝ)*K)) := mul_nonneg (mul_nonneg (partConstant_pos hp).le hJ.le) (Real.sqrt_nonneg _)
  rw [← ENNReal.ofReal_add nQ nQ,← ENNReal.ofReal_add (add_nonneg nQ nQ) (add_nonneg nQ nQ),← ENNReal.ofReal_mul n0]
  congr 1
  ring

end CriticalSliced.Sampling

namespace CriticalSliced.Sampling
open MeasureTheory ProbabilityTheory Set
open OMA.S_arxiv_2610_12740
open scoped NNReal ENNReal

private def markAt {Ω : Type*} [Zero Ω] (i : ℕ) (z : RandomSample Ω) : Ω :=
  if h : i<z.1 then z.2 ⟨i,h⟩ else 0

private lemma measurable_markAt {Ω : Type*} [Zero Ω] [MeasurableSpace Ω] (i : ℕ) :
    Measurable (markAt (Ω:=Ω) i) := by
  intro s hs
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  by_cases h : i<n
  · exact (show Measurable (fun x : Fin n→Ω => markAt i ⟨n,x⟩) by
      simpa only [markAt,dif_pos h] using measurable_pi_apply (X:=fun _ : Fin n => Ω) (⟨i,h⟩ : Fin n)) hs
  · exact (show Measurable (fun x : Fin n→Ω => markAt i ⟨n,x⟩) by
      simp only [markAt,dif_neg h]; exact measurable_const) hs

private lemma measurable_length {Ω : Type*} [MeasurableSpace Ω] :
    Measurable (fun z : RandomSample Ω => z.1) := by
  intro s hs
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  exact (measurable_const : Measurable (fun _ : Fin n→Ω => n)) hs

/-- Joint measurability of transforming every observation by a parameterized measurement. -/
theorem measurable_variableMarks {Ω Λ Θ : Type*} [Zero Ω]
    [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace Θ]
    (f : Θ→Ω→Λ) (mf : Measurable (fun q : Θ×Ω => f q.1 q.2)) :
    Measurable (fun q : Θ×RandomSample Ω => mapMarks (f q.1) q.2) := by
  let g (q : Θ×RandomSample Ω) (n : ℕ) : RandomSample Λ := ⟨n,fun i => f q.1 (markAt i.val q.2)⟩
  have m (n : ℕ) : Measurable (fun q => g q n) := (measurable_sampleMk n).comp
    (measurable_pi_lambda _ (fun i : Fin n => mf.comp (measurable_fst.prodMk ((measurable_markAt i.val).comp measurable_snd))))
  have mg : Measurable (fun q : (Θ×RandomSample Ω)×ℕ => g q.1 q.2) := measurable_from_prod_countable_left m
  have eq (q : Θ×RandomSample Ω) : mapMarks (f q.1) q.2=g q q.2.1 := by
    rcases q with ⟨θ,⟨n,x⟩⟩
    simp [g,markAt,mapMarks]
  simpa only [eq,Function.comp_def,id_eq] using mg.comp (measurable_id.prodMk (measurable_length.comp measurable_snd))

private lemma measurable_project_pair {d : ℕ} : Measurable (fun q : Direction d × Point d => project q.1 q.2) := by
  unfold project
  fun_prop

private noncomputable abbrev projectedLaw {d : ℕ} (μ : ProbabilityMeasure (Point d)) (θ : Direction d) : Measure ℝ :=
  (μ : Measure (Point d)).map (project θ)

private instance projected_probability {d : ℕ} (μ : ProbabilityMeasure (Point d)) (θ : Direction d) :
    IsProbabilityMeasure (projectedLaw μ θ) :=
  Measure.isProbabilityMeasure_map ((continuous_const.inner continuous_id).measurable : Measurable (project θ)).aemeasurable

private lemma measurable_projectedCDF {d : ℕ} (μ : ProbabilityMeasure (Point d)) :
    Measurable (fun w : Direction d × ℝ => (projectedLaw μ w.1).real (Iic w.2)) := by
  let s := {q : (Direction d × ℝ) × Point d | project q.1.1 q.2 ≤ q.1.2}
  have ms : MeasurableSet s := measurableSet_le
    (measurable_project_pair.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    (measurable_snd.comp measurable_fst)
  have h := (measurable_measure_prodMk_left (ν:=(μ : Measure (Point d))) ms).ennreal_toReal
  have eq (w : Direction d × ℝ) : (projectedLaw μ w.1).real (Iic w.2)=((μ : Measure (Point d)) (Prod.mk w ⁻¹' s)).toReal := by
    exact congrArg ENNReal.toReal (Measure.map_apply (continuous_const.inner continuous_id).measurable measurableSet_Iic)
  simpa only [eq] using h

/-- The directional optimal transport cost is jointly assembled from measurable projected
distribution functions. This holds even for directions with infinite moments. -/
theorem measurable_directional_transport {d : ℕ} (μ ν : ProbabilityMeasure (Point d)) {p : ℝ} (hp : 1≤p) :
    Measurable (fun θ => transportPower p (projectedLaw μ θ) (projectedLaw ν θ)) := by
  rcases eq_or_lt_of_le hp with h|h
  · subst p
    simp_rw [TranLayer.transportPower_one_eq_cdf]
    exact (ENNReal.measurable_ofReal.comp (((measurable_projectedCDF μ).sub (measurable_projectedCDF ν)).abs)).lintegral_prod_right'
  · have m (α β : ProbabilityMeasure (Point d)) : Measurable (fun w : Direction d × (ℝ×ℝ) =>
        TranLayer.marginalHinge (projectedLaw α w.1) (projectedLaw β w.1) p w.2) := by
      let X : Direction d × (ℝ×ℝ)→ℝ := fun w => w.2.1
      let Y : Direction d × (ℝ×ℝ)→ℝ := fun w => w.2.2
      have mX : Measurable X := measurable_fst.comp measurable_snd
      have mY : Measurable Y := measurable_snd.comp measurable_snd
      apply Measurable.ite (measurableSet_le mX mY) _ measurable_const
      exact (ENNReal.measurable_ofReal.comp ((mY.sub mX).pow_const _)).mul
        (ENNReal.measurable_ofReal.comp ((((measurable_projectedCDF α).comp (measurable_fst.prodMk mX)).sub
          ((measurable_projectedCDF β).comp (measurable_fst.prodMk mY))).max measurable_const))
    simp_rw [OMA.S_arxiv_2610_12740.transportPower_eq_marginalHinges _ _ h]
    exact measurable_const.mul (((m μ ν).add (m ν μ)).lintegral_prod_right')

private noncomputable def projectedPair {d : ℕ} (θ : Direction d) (z : RandomSample (Point d)×RandomSample (Point d)) :=
  (mapMarks (project θ) z.1,mapMarks (project θ) z.2)

private lemma measurable_projectedPair {d : ℕ} : Measurable (fun q : Direction d × (RandomSample (Point d)×RandomSample (Point d)) =>
    projectedPair q.1 q.2) := by
  have m := measurable_variableMarks (@project d) measurable_project_pair
  exact (m.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
    (m.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

/-- Projecting both independent Poisson clouds preserves their two-sample law. -/
theorem projectedPair_preserving {d : ℕ} (μ ν : ProbabilityMeasure (Point d)) (θ : Direction d) (k : ℝ≥0) :
    MeasurePreserving (projectedPair θ) ((poissonSample k (μ : Measure (Point d))).prod (poissonSample k (ν : Measure (Point d))))
      ((poissonSample k (projectedLaw μ θ)).prod (poissonSample k (projectedLaw ν θ))) := by
  have m : Measurable (project θ) := (continuous_const.inner continuous_id).measurable
  exact (MeasurePreserving.mk (measurable_mapMarks m) (map_poissonSample (μ : Measure (Point d)) k m)).prod
    (MeasurePreserving.mk (measurable_mapMarks m) (map_poissonSample (ν : Measure (Point d)) k m))

/-- A common sample estimator in arbitrary dimension, formed by averaging over every direction. -/
noncomputable def sphereEstimator {d : ℕ} (p k K : ℝ) (z : RandomSample (Point d)×RandomSample (Point d)) : ℝ :=
  ∫ θ, lineEstimator p k K (projectedPair θ z) ∂directionLaw d

theorem measurable_sphereEstimator {d : ℕ} (p k K : ℝ) [SFinite (directionLaw d)] :
    Measurable (@sphereEstimator d p k K) :=
  (((measurable_lineEstimator p k K).comp measurable_projectedPair).comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable

end CriticalSliced.Sampling
