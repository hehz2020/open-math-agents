import OMAReductions.R_arxiv_2611_22414_R1

open Filter MeasureTheory Set Real
open scoped Topology BigOperators

namespace TianTauber

/-- The normalizing weight for a power with an integral logarithmic correction. -/
noncomputable def weight (a : ℝ) (q : ℕ) (t : ℝ) := t ^ a / (Real.log t) ^ q

lemma weight_pos {a t : ℝ} (q : ℕ) (ht : 1 < t) : 0 < weight a q t := by
  exact div_pos (Real.rpow_pos_of_pos (by linarith) _) (pow_pos (Real.log_pos ht) _)

/-- Dilation of the Laplace parameter multiplies the limit by c to the power -a. -/
lemma dilation {a A : ℝ} {q : ℕ} {Z : ℝ → ℝ}
    (h : Tendsto (fun t => weight a q t * Z t) atTop (𝓝 A)) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t => weight a q t * Z (c * t)) atTop (𝓝 (A / c ^ a)) := by
  have hct : Tendsto (fun t : ℝ => c * t) atTop atTop :=
    tendsto_id.const_mul_atTop hc
  have hr : Tendsto (fun t : ℝ => 1 + Real.log c / Real.log t) atTop (𝓝 1) := by
    have hz := (tendsto_const_nhds (x := Real.log c)).div_atTop Real.tendsto_log_atTop
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hz
  have hadj := (((h.comp hct).mul (hr.pow q)).div_const (c ^ a))
  simp only [one_pow, mul_one] at hadj
  apply hadj.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ), hct.eventually (eventually_gt_atTop (1 : ℝ))] with t ht hct'
  change (weight a q (c * t) * Z (c * t)) * (1 + Real.log c / Real.log t) ^ q / c ^ a = _
  have ht0 : 0 < t := by linarith
  have hlog : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have hsum : Real.log c + Real.log t ≠ 0 := by
    rw [← Real.log_mul hc.ne' ht0.ne']
    exact (Real.log_pos hct').ne'
  have hratio : 1 + Real.log c / Real.log t =
      (Real.log c + Real.log t) / Real.log t := by field_simp; ring
  rw [weight, weight, hratio, Real.mul_rpow hc.le ht0.le, Real.log_mul hc.ne' ht0.ne', div_pow]
  field_simp [hsum, hlog, (Real.rpow_pos_of_pos hc a).ne']

private noncomputable def y (s : ℝ) := Real.exp (-s)

private lemma y_mem {s : ℝ} (hs : 0 ≤ s) : y s ∈ Icc (0 : ℝ) 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩

private lemma y_pow (s : ℝ) (k : ℕ) : y s * y s ^ k = Real.exp (-((k + 1 : ℝ) * s)) := by
  rw [y, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

private lemma gammaWeight_integrable {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun s : ℝ => s ^ (a-1) * y s) (Ioi 0) := by
  simpa [y] using (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a - 1) (b := 1)
    (by linarith) (by norm_num) (by norm_num))

private lemma gamma_moment {a : ℝ} (ha : 0 < a) (k : ℕ) :
    (∫ s : ℝ in Ioi 0, (s ^ (a - 1) * y s) * y s ^ k) =
      Real.Gamma a / (k + 1 : ℝ) ^ a := by
  simp_rw [mul_assoc, y_pow]
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi ha (by positivity),
    Real.div_rpow (by norm_num) (by positivity), Real.one_rpow]
  ring

private lemma integral_y_pow {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) (t : ℝ) (k : ℕ) :
    (∫ x, y (t * X x) * y (t * X x) ^ k ∂P) =
    ∫ x, Real.exp (-((k + 1 : ℝ) * t) * X x) ∂P := by
  apply integral_congr_ae
  filter_upwards with x
  rw [y_pow]
  congr 1
  ring

/-- Every moment of the exponentially tilted distribution on the compact unit interval. -/
theorem tilted_moment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ)
    {a A : ℝ} {q : ℕ}
    (hl : Tendsto (fun t => weight a q t * ∫ x, Real.exp (-t * X x) ∂P) atTop (𝓝 A))
    (k : ℕ) :
    Tendsto (fun t => weight a q t *
      ∫ x, Real.exp (-(t * X x)) * Real.exp (-(t * X x)) ^ k ∂P)
      atTop (𝓝 (A / (k + 1 : ℝ) ^ a)) := by
  change Tendsto (fun t => weight a q t * ∫ x, y (t * X x) * y (t * X x) ^ k ∂P) _ _
  simp_rw [integral_y_pow]
  exact dilation hl (c := (k : ℝ) + 1) (by positivity)


private lemma weighted_integrable {B : Type*} [MeasurableSpace B] {m : Measure B}
    {G Z : B → ℝ} (hG : Integrable G m) (hZ : Measurable Z)
    (hs : ∀ᵐ x ∂m, Z x ∈ Icc (0 : ℝ) 1) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun x => G x * f (Z x)) m := by
  obtain ⟨u, _, hub⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) hf.abs.continuousOn
  refine (hG.norm.const_mul |f u|).mono'
    (hG.aestronglyMeasurable.mul (hf.measurable.comp hZ).aestronglyMeasurable) ?_
  filter_upwards [hs] with x hx
  simp only [Real.norm_eq_abs, abs_mul]
  simpa [mul_comm] using mul_le_mul_of_nonneg_left (hub hx) (abs_nonneg (G x))

private lemma weighted_error {B : Type*} [MeasurableSpace B] {m : Measure B}
    {G Z : B → ℝ} (hG : Integrable G m) (hg : 0 ≤ᵐ[m] G) (hZ : Measurable Z)
    (hs : ∀ᵐ x ∂m, Z x ∈ Icc (0 : ℝ) 1) {f g : ℝ → ℝ} (hf : Continuous f)
    (hgc : Continuous g) {η : ℝ} (hfg : ∀ z ∈ Icc (0 : ℝ) 1, |f z - g z| ≤ η) :
    |(∫ x, G x * f (Z x) ∂m) - ∫ x, G x * g (Z x) ∂m| ≤ η * ∫ x, G x ∂m := by
  have hF := weighted_integrable hG hZ hs hf
  have hH := weighted_integrable hG hZ hs hgc
  rw [← integral_sub hF hH, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae (hF.sub hH).norm
    (hG.const_mul η) ?_)
  filter_upwards [hg, hs] with x hx hz
  change 0 ≤ G x at hx
  change |G x * f (Z x) - G x * g (Z x)| ≤ η * G x
  rw [← mul_sub, abs_mul, abs_of_nonneg hx]
  simpa [mul_comm] using mul_le_mul_of_nonneg_left (hfg _ hz) hx

private lemma weighted_polynomial {B : Type*} [MeasurableSpace B] {m : Measure B}
    {G Z : B → ℝ} (hG : Integrable G m) (hZ : Measurable Z)
    (hs : ∀ᵐ x ∂m, Z x ∈ Icc (0 : ℝ) 1) (p : Polynomial ℝ) :
    (∫ x, G x * p.eval (Z x) ∂m) =
      ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * ∫ x, G x * (Z x)^k ∂m := by
  have hi (k : ℕ) : Integrable (fun x => p.coeff k * (G x * (Z x)^k)) m := (weighted_integrable hG hZ hs
    (continuous_id.pow k : Continuous (fun z : ℝ => z ^ k))).const_mul (p.coeff k)
  have he (x : B) : G x * p.eval (Z x) =
      ∑ k ∈ Finset.range (p.natDegree+1), p.coeff k * (G x * (Z x)^k) := by
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [he]
  rw [integral_finsetSum _ fun k _ => hi k]
  simp_rw [integral_const_mul]

private lemma y_meas : Measurable y := Real.continuous_exp.measurable.comp measurable_neg

private lemma sample_y_int {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) (hn : ∀ x, 0 ≤ X x) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x => y (t * X x)) P := by
  refine (integrable_const (1 : ℝ)).mono'
    ((y_meas.comp (hX.const_mul _)).aestronglyMeasurable) ?_
  filter_upwards with x
  have hx := y_mem (mul_nonneg ht (hn x))
  simpa [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2

private lemma limit_y_mem :
    ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), y s ∈ Icc (0 : ℝ) 1 := by
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with s hs
  exact y_mem (le_of_lt hs)

private lemma gammaWeight_nn (a : ℝ) :
    0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun s : ℝ => s ^ (a-1) * y s) := by
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with s hs
  exact mul_nonneg (Real.rpow_nonneg (le_of_lt hs) _) (Real.exp_pos _).le

private lemma sample_y_lim {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ)
    {a A : ℝ} {q : ℕ}
    (hl : Tendsto (fun t => weight a q t * ∫ x, Real.exp (-t * X x) ∂P) atTop (𝓝 A)) :
    Tendsto (fun t => weight a q t * ∫ x, y (t * X x) ∂P) atTop (𝓝 A) := by
  simpa [y, neg_mul] using hl

private lemma polynomial_limit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) (hn : ∀ x, 0 ≤ X x)
    {a M : ℝ} (ha : 0 < a) {q : ℕ}
    (hl : Tendsto (fun t => weight a q t * ∫ x, Real.exp (-t * X x) ∂P)
      atTop (𝓝 (M * Real.Gamma a))) (p : Polynomial ℝ) :
    Tendsto (fun t => weight a q t * ∫ x, y (t * X x) * p.eval (y (t * X x)) ∂P)
      atTop (𝓝 (M * ∫ s in Ioi 0, (s ^ (a-1) * y s) * p.eval (y s))) := by
  rw [weighted_polynomial (gammaWeight_integrable ha) y_meas limit_y_mem p, Finset.mul_sum]
  simp_rw [gamma_moment ha]
  have hm (k : ℕ) := (tilted_moment P X hl k).const_mul (p.coeff k)
  have H := tendsto_finsetSum (Finset.range (p.natDegree + 1)) fun k _ => hm k
  have hv : (∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * (M * Real.Gamma a / (k+1:ℝ)^a)) =
      ∑ k ∈ Finset.range (p.natDegree + 1), M * (p.coeff k * (Real.Gamma a / (k+1:ℝ)^a)) :=
    Finset.sum_congr rfl fun k _ => by ring
  rw [← hv]
  apply H.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [weighted_polynomial (Z := fun x => y (t * X x)) (sample_y_int P hX hn ht) (y_meas.comp (hX.const_mul _))
      (ae_of_all _ fun x => y_mem (mul_nonneg ht (hn x))) p, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by dsimp [y]; ring

/-- Polynomial density extends convergence to every continuous test function on the
compactified Laplace variable. The limit is an explicit gamma-kernel integral. -/
theorem continuous_test_limit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) (hn : ∀ x, 0 ≤ X x)
    {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M) {q : ℕ}
    (hl : Tendsto (fun t => weight a q t * ∫ x, Real.exp (-t * X x) ∂P)
      atTop (𝓝 (M * Real.Gamma a))) {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun t => weight a q t * ∫ x, y (t * X x) * f (y (t * X x)) ∂P)
      atTop (𝓝 (M * ∫ s in Ioi 0, (s ^ (a-1) * y s) * f (y s))) := by
  let A := M * Real.Gamma a
  have hA : 0 ≤ A := mul_nonneg hM (Real.Gamma_pos_of_pos ha).le
  have mass := sample_y_lim P X hl
  have small := mass.eventually (gt_mem_nhds (show M * Real.Gamma a < A + 1 by dsimp [A]; linarith))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let η := ε / (4 * (A + 1))
  have hη : 0 < η := div_pos hε (by positivity)
  have key : η * (A+1) = ε / 4 := by dsimp [η]; field_simp
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn η hη
  have hc : Continuous (fun z : ℝ => p.eval z) := p.continuous
  have limErr := weighted_error (gammaWeight_integrable ha) (gammaWeight_nn a) y_meas
    limit_y_mem hc hf (fun z hz => (hp z hz).le)
  have gammaMass : (∫ s : ℝ in Ioi 0, s ^ (a-1) * y s) = Real.Gamma a := by
    simpa using gamma_moment ha 0
  rw [gammaMass] at limErr
  have realErr : |M * (∫ s in Ioi 0, (s ^ (a-1) * y s) * p.eval (y s)) -
      M * (∫ s in Ioi 0, (s ^ (a-1) * y s) * f (y s))| ≤ η * A := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hM]
    calc _ ≤ M * (η * Real.Gamma a) := mul_le_mul_of_nonneg_left limErr hM
         _ = _ := by dsimp [A]; ring
  have poly := (Metric.tendsto_nhds.mp (polynomial_limit P hX hn ha hl p)) (ε/4) (by linarith)
  filter_upwards [small, poly, eventually_gt_atTop (1 : ℝ)] with t ht1 ht2 ht
  rw [Real.dist_eq] at ht2 ⊢
  have ht0 : 0 ≤ t := by linarith
  have e := weighted_error (sample_y_int P hX hn ht0)
    (ae_of_all _ fun x => (y_mem (mul_nonneg ht0 (hn x))).1)
    (y_meas.comp (hX.const_mul _)) (ae_of_all _ fun x => y_mem (mul_nonneg ht0 (hn x)))
    hc hf (fun z hz => (hp z hz).le)
  have obsErr : |weight a q t * (∫ x, y (t * X x) * f (y (t * X x)) ∂P) -
      weight a q t * (∫ x, y (t * X x) * p.eval (y (t * X x)) ∂P)| ≤ η * (A + 1) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (weight_pos q ht).le, abs_sub_comm]
    calc _ ≤ weight a q t * (η * ∫ x, y (t * X x) ∂P) :=
            mul_le_mul_of_nonneg_left e (weight_pos q ht).le
         _ = η * (weight a q t * ∫ x, y (t * X x) ∂P) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left ht1.le hη.le
  rw [key] at obsErr
  have e2 : η * A ≤ ε/4 := by rw [← key]; nlinarith
  rcases abs_le.mp obsErr with ⟨h1, h2⟩
  rcases abs_lt.mp ht2 with ⟨h3, h4⟩
  rcases abs_le.mp (realErr.trans e2) with ⟨h5, h6⟩
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private noncomputable def threshold := Real.exp (-1)

private noncomputable def ramp (n : ℕ) (b z : ℝ) :=
  max 0 (min 1 (b + (n : ℝ) * (z - threshold))) / max z threshold

private lemma ramp_cont (n : ℕ) (b : ℝ) : Continuous (ramp n b) := by
  unfold ramp
  apply Continuous.div
  · fun_prop
  · fun_prop
  · exact fun z => (lt_of_lt_of_le (Real.exp_pos _) (le_max_right z threshold)).ne'

private lemma ramp_range (n : ℕ) (b z : ℝ) :
    0 ≤ ramp n b z ∧ ramp n b z ≤ 1 / threshold := by
  have hc : 0 < threshold := Real.exp_pos _
  have hd := hc.trans_le (le_max_right z threshold)
  refine ⟨div_nonneg (le_max_left ..) hd.le, ?_⟩
  exact div_le_div₀ (by norm_num) (max_le (by norm_num) (min_le_left ..)) hc (le_max_right ..)

private lemma compare_ramp (n : ℕ) (s : ℝ) :
    y s * ramp n 0 (y s) ≤ (if s ≤ 1 then 1 else 0) ∧
    (if s ≤ 1 then (1 : ℝ) else 0) ≤ y s * ramp n 1 (y s) := by
  have hy : 0 < y s := Real.exp_pos _
  have hc : 0 < threshold := Real.exp_pos _
  by_cases hs : s ≤ 1
  · have hc' : threshold ≤ y s := Real.exp_le_exp.mpr (by linarith)
    have hn : 0 ≤ (n : ℝ) * (y s - threshold) := mul_nonneg (by positivity) (sub_nonneg.mpr hc')
    simp only [if_pos hs, ramp, max_eq_left hc', zero_add, min_eq_left (by linarith : (1:ℝ) ≤ 1 + n*(y s-threshold)), max_eq_right zero_le_one]
    constructor
    · calc
        _ = max 0 (min 1 ((n : ℝ)*(y s-threshold))) := by field_simp
        _ ≤ 1 := max_le zero_le_one (min_le_left _ _)
    · field_simp; exact le_rfl
  · have hc' : y s < threshold := Real.exp_lt_exp.mpr (by linarith)
    have hn : (n : ℝ) * (y s - threshold) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hc'.le)
    simp only [if_neg hs]
    constructor
    · simp [ramp, max_eq_left (show min 1 ((n:ℝ)*(y s-threshold)) ≤ 0 from (min_le_right _ _).trans hn)]
    · exact mul_nonneg hy.le (ramp_range _ _ _).1

private lemma gamma_cut_value {a : ℝ} (ha : 0 < a) :
    (∫ s : ℝ in Ioi 0, (if s ≤ 1 then s ^ (a-1) else 0)) = 1/a := by
  have he : (fun s : ℝ => if s ≤ 1 then s ^ (a-1) else 0) =
      (Iic 1).indicator (fun s : ℝ => s ^ (a-1)) := by
    funext s; simp [Set.indicator_apply]
  rw [he, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    inter_comm, Ioi_inter_Iic, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  rw [integral_rpow (Or.inl (by linarith))]
  have h : a - 1 + 1 = a := by ring
  simp [h, Real.zero_rpow ha.ne']

private lemma gamma_ramp_limit {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun n => ∫ s : ℝ in Ioi 0, (s ^ (a-1) * y s) * ramp n b (y s))
      atTop (𝓝 (1/a)) := by
  rw [← gamma_cut_value ha]
  let m : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hG := gammaWeight_integrable ha
  have hnn := gammaWeight_nn a
  have hc : 0 < threshold := Real.exp_pos _
  apply tendsto_integral_of_dominated_convergence (fun s : ℝ => 1/threshold * (s ^ (a-1) * y s))
  · intro n
    exact (weighted_integrable hG y_meas limit_y_mem (ramp_cont n b)).aestronglyMeasurable
  · exact hG.const_mul _
  · intro n
    filter_upwards [hnn] with s hs
    change 0 ≤ s ^ (a-1) * y s at hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hs, abs_of_nonneg (ramp_range _ _ _).1]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (ramp_range n b (y s)).2 hs
  · have hn1 : ∀ᵐ s ∂m, s ≠ 1 := by
      exact ae_restrict_of_ae (volume.ae_ne (1 : ℝ))
    filter_upwards [hn1] with s hs
    rcases lt_or_gt_of_ne hs with hlt | hgt
    · have hlt' : threshold < y s := Real.exp_lt_exp.mpr (by linarith)
      have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (sub_pos.mpr hlt')
      have ev := hn.eventually (eventually_ge_atTop (1 - b))
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [ev] with n h
      have hk : 1 ≤ b + (n : ℝ) * (y s - threshold) := by linarith
      simp only [if_pos hlt.le, ramp, min_eq_left hk, max_eq_right zero_le_one, max_eq_left hlt'.le]
      field_simp [(Real.exp_pos (-s)).ne', show y s ≠ 0 from (Real.exp_pos _).ne']
    · have hlt' : y s < threshold := Real.exp_lt_exp.mpr (by linarith)
      have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (sub_pos.mpr hlt')
      have ev := hn.eventually (eventually_ge_atTop b)
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [ev] with n h
      have hk : b + (n : ℝ) * (y s - threshold) ≤ 0 := by nlinarith
      simp only [if_neg hgt.not_ge, ramp, max_eq_left ((min_le_right _ _).trans hk), zero_div, mul_zero]

private lemma laplace_to_cdf_atTop {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) (hn : ∀ x, 0 ≤ X x)
    {a K : ℝ} (ha : 0 < a) {q : ℕ}
    (hl : Tendsto (fun t => weight a q t * ∫ x, Real.exp (-t * X x) ∂P)
      atTop (𝓝 (Real.Gamma (a+1) * K))) :
    Tendsto (fun t : ℝ => weight a q t * P.real {x | t * X x ≤ 1}) atTop (𝓝 K) := by
  let M := a*K
  have hA : 0 ≤ Real.Gamma (a+1)*K := by
    apply ge_of_tendsto hl
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    exact mul_nonneg (weight_pos _ ht).le (integral_nonneg fun _ => (Real.exp_pos _).le)
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_right hA (Real.Gamma_pos_of_pos (by linarith))
  have hM : 0 ≤ M := mul_nonneg ha.le hK
  have hscale : Real.Gamma (a+1)*K = M * Real.Gamma a := by
    rw [Real.Gamma_add_one ha.ne']; dsimp [M]; ring
  rw [hscale] at hl
  have sm (n : ℕ) (b : ℝ) := continuous_test_limit P hX hn ha hM hl (ramp_cont n b)
  have lim (b : ℝ) : Tendsto (fun n => M * ∫ s in Ioi 0,
      (s ^ (a-1) * y s) * ramp n b (y s)) atTop (𝓝 K) := by
    have h := (gamma_ramp_limit ha b).const_mul M
    convert h using 2
    dsimp [M]
    field_simp
  have bracket (n : ℕ) {t : ℝ} (ht : 1 < t) :
      weight a q t * (∫ x, y (t * X x) * ramp n 0 (y (t * X x)) ∂P) ≤
        weight a q t * P.real {x | t * X x ≤ 1} ∧
      weight a q t * P.real {x | t * X x ≤ 1} ≤
        weight a q t * ∫ x, y (t * X x) * ramp n 1 (y (t * X x)) ∂P := by
    have ht0 : 0 ≤ t := by linarith
    have smeas : MeasurableSet {x | t * X x ≤ 1} := measurableSet_le (hX.const_mul _) measurable_const
    have hi : Integrable (fun x => if t * X x ≤ 1 then (1 : ℝ) else 0) P :=
      (integrable_const (1 : ℝ)).indicator smeas
    have he : P.real {x | t * X x ≤ 1} = ∫ x, (if t * X x ≤ 1 then (1 : ℝ) else 0) ∂P := by
      simpa [Set.indicator_apply] using (integral_indicator_const (μ := P) (1 : ℝ) smeas).symm
    have hr (b : ℝ) := weighted_integrable (sample_y_int P hX hn ht0)
      (y_meas.comp (hX.const_mul _)) (ae_of_all _ fun x => y_mem (mul_nonneg ht0 (hn x))) (ramp_cont n b)
    rw [he]
    exact ⟨mul_le_mul_of_nonneg_left (integral_mono (hr 0) hi fun x => (compare_ramp n (t * X x)).1)
              (weight_pos _ ht).le,
           mul_le_mul_of_nonneg_left (integral_mono hi (hr 1) fun x => (compare_ramp n (t * X x)).2)
              (weight_pos _ ht).le⟩
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨n, hn'⟩ := ((lim 0).eventually (lt_mem_nhds hb)).exists
    filter_upwards [(sm n 0).eventually (lt_mem_nhds hn'), eventually_gt_atTop (1 : ℝ)] with t h ht
    exact h.trans_le (bracket n ht).1
  · intro b hb
    obtain ⟨n, hn'⟩ := ((lim 1).eventually (gt_mem_nhds hb)).exists
    filter_upwards [(sm n 1).eventually (gt_mem_nhds hn'), eventually_gt_atTop (1 : ℝ)] with t h ht
    exact lt_of_le_of_lt (bracket n ht).2 h

/-- Karamata–Feller for a positive power and a nonnegative integral logarithmic exponent. -/
theorem karamata {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) (hn : ∀ x, 0 ≤ X x)
    {a K : ℝ} (ha : 0 < a) {q : ℕ}
    (hl : Tendsto (fun t : ℝ => t ^ a / (Real.log t) ^ q *
      ∫ x, Real.exp (-t * X x) ∂P) atTop (𝓝 (Real.Gamma (a+1) * K))) :
    Tendsto (fun ε : ℝ => P.real {x | X x ≤ ε} /
      (ε ^ a * (Real.log (1/ε))^q)) (𝓝[>] 0) (𝓝 K) := by
  have h := (laplace_to_cdf_atTop P hX hn ha hl).comp tendsto_inv_nhdsGT_zero
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  change weight a q ε⁻¹ * P.real {x | ε⁻¹ * X x ≤ 1} = _
  have he : {x | ε⁻¹ * X x ≤ 1} = {x | X x ≤ ε} := by
    ext x
    change ε⁻¹ * X x ≤ 1 ↔ _
    rw [← div_eq_inv_mul, div_le_iff₀ hε, one_mul]
    rfl
  rw [he, weight, Real.inv_rpow hε.le, one_div]
  ring

end TianTauber

/-- The Karamata–Feller step of the Tian reduction proposed by perturbedmuffin. -/
theorem OMA.solution : OMA.R_arxiv_2611_22414_R1.H3 := by
  intro Ω mΩ P hP X hX hn a ha q K hl
  letI := hP
  exact TianTauber.karamata P hX hn ha hl
