import OMAStatements.S_mo_334112
import Mathlib

/-!
Melika's question on MathOverflow (2019), number 334112.
An arbitrary Bernoulli sum can put all its mass at zero and at N, leaving
only k/N of its mean after truncation. The proof works for every cap and
every positive tail tolerance. The separate independent-trial result below
uses a second moment inequality. In the original discussion, fedja gave a
different bound using log-concavity.
-/

open OMA.S_mo_334112

private theorem arbitrarily_small (k : ℕ) (α c : ℝ) (hα : 0 < α)
    (hα1 : α ≤ 1) (hc : 0 < c) :
    ∃ (s : Finset ℕ) (w : ℕ → ℝ),
      (∀ x ∈ s, 0 ≤ w x) ∧ (∑ x ∈ s, w x) = 1 ∧
      0 < expect s w (fun x => (x : ℝ)) ∧
      expect s w (fun x => if k < x then 1 else 0) < α ∧
      expect s w (fun x => (min x k : ℕ)) <
        c * expect s w (fun x => (x : ℝ)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (k : ℝ) ((k : ℝ) / c))
  have hNk : k < N := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hN)
  have hNc : (k : ℝ) < (N : ℝ) * c :=
    (div_lt_iff₀ hc).mp (lt_of_le_of_lt (le_max_right _ _) hN)
  have hN0 : N ≠ 0 := by omega
  let w : ℕ → ℝ := fun x => if x = 0 then 1 - α / 2 else α / 2
  refine ⟨{0, N}, w, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _
    dsimp [w]
    split <;> linarith
  · simp [w, hN0, Ne.symm hN0]
  · simp [expect, w, hN0, Ne.symm hN0]
    positivity
  · simpa [expect, w, hN0, Ne.symm hN0, hNk] using (show α / 2 < α by linarith)
  · have hmin : min (N : ℝ) (k : ℝ) = (k : ℝ) :=
      min_eq_right (by exact_mod_cast hNk.le)
    simp [expect, w, hN0, Ne.symm hN0, hmin]
    calc
      α / 2 * (k : ℝ) < α / 2 * ((N : ℝ) * c) :=
        mul_lt_mul_of_pos_left hNc (by positivity)
      _ = _ := by ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334112.main) := by
  intro h
  obtain ⟨c, hc, uniform⟩ := h 4 (by decide) (1/5) (by norm_num) (by norm_num)
  obtain ⟨s, w, hw, hs, hmean, htail, hratio⟩ :=
    arbitrarily_small 4 (1/5) c (by norm_num) (by norm_num) hc
  exact (not_lt_of_ge (uniform s w hw hs hmean htail)) hratio

namespace OMA.TruncatedBernoulli

/-- Expectation of f of the sum of independent trials with the listed probabilities. -/
def trialMean : List ℝ → (ℕ → ℝ) → ℝ
  | [], f => f 0
  | p :: ps, f =>
    (1 - p) * trialMean ps f + p * trialMean ps (fun x => f (x + 1))

private lemma affine (ps : List ℝ) (a b c d e : ℝ) (f g h j : ℕ → ℝ) :
    trialMean ps (fun x => a * f x + b * g x + c * h x + d * j x + e) =
    a * trialMean ps f + b * trialMean ps g + c * trialMean ps h +
      d * trialMean ps j + e := by
  induction ps generalizing f g h j with
  | nil => rfl
  | cons p ps ih =>
    simp only [trialMean, ih]
    ring

private lemma positive (ps : List ℝ) (valid : ∀ p ∈ ps, p ∈ Set.Icc (0 : ℝ) 1)
    (f : ℕ → ℝ) (hf : ∀ x, 0 ≤ f x) : 0 ≤ trialMean ps f := by
  induction ps generalizing f with
  | nil => exact hf 0
  | cons p ps ih =>
    have hp := valid p (by simp)
    have vs : ∀ t ∈ ps, t ∈ Set.Icc (0 : ℝ) 1 := fun t ht => valid t (by simp [ht])
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp.2) (ih vs f hf))
      (mul_nonneg hp.1 (ih vs _ (fun x => hf (x + 1))))

private lemma second_moment (ps : List ℝ) (valid : ∀ p ∈ ps, p ∈ Set.Icc (0 : ℝ) 1) :
    trialMean ps (fun x => (x : ℝ)^2) ≤
      (trialMean ps (fun x => (x : ℝ)))^2 + trialMean ps (fun x => (x : ℝ)) := by
  induction ps with
  | nil => simp [trialMean]
  | cons p ps ih =>
    have vs : ∀ t ∈ ps, t ∈ Set.Icc (0 : ℝ) 1 := fun t ht => valid t (by simp [ht])
    have ind := ih vs
    let f : ℕ → ℝ := fun x => (x : ℝ)
    let g : ℕ → ℝ := fun x => (x : ℝ)^2
    have shifted : trialMean ps (fun x => ((x + 1 : ℕ) : ℝ)) = trialMean ps f + 1 := by
      simpa [f] using affine ps 1 0 0 0 1 f f f f
    have shifted_sq : trialMean ps (fun x => ((x + 1 : ℕ) : ℝ)^2) =
        trialMean ps g + 2 * trialMean ps f + 1 := by
      convert affine ps 1 2 0 0 1 g f f f using 1
      · congr 1
        funext x
        simp [f, g]
        ring
      · ring
    simp only [trialMean, shifted, shifted_sq]
    change trialMean ps g ≤ (trialMean ps f)^2 + trialMean ps f at ind
    change (1-p) * trialMean ps g + p * (trialMean ps g + 2 * trialMean ps f + 1) ≤
      ((1-p)*trialMean ps f + p*(trialMean ps f + 1))^2 +
      ((1-p)*trialMean ps f + p*(trialMean ps f + 1))
    nlinarith [sq_nonneg p]

/-- A dimension-free bound for independent trials. Here q is the chance of staying
at or below the cap, and mu is the untruncated mean. -/
theorem independent_bound (ps : List ℝ) (valid : ∀ p ∈ ps, p ∈ Set.Icc (0 : ℝ) 1)
    (k : ℕ) (hk : 0 < k) :
    let μ := trialMean ps (fun x => (x : ℝ))
    let q := trialMean ps (fun x => if x ≤ k then (1 : ℝ) else 0)
    (4 * (k : ℝ) - 1) * q * μ ≤
      4 * (k : ℝ) * trialMean ps (fun x => (min x k : ℕ)) := by
  let f : ℕ → ℝ := fun x => (x : ℝ)
  let g : ℕ → ℝ := fun x => (x : ℝ)^2
  let b : ℕ → ℝ := fun x => if x ≤ k then 1 else 0
  let t : ℕ → ℝ := fun x => (min x k : ℕ)
  let μ := trialMean ps f
  let q := trialMean ps b
  let K : ℝ := k
  change (4*K-1)*q*μ ≤ 4*K*trialMean ps t
  have hq : 0 ≤ q := positive ps valid b (by intro x; simp [b]; split <;> norm_num)
  rcases eq_or_lt_of_le hq with hzero | hpos
  · rw [← hzero]
    have ht : 0 ≤ trialMean ps t := positive ps valid t (by intro x; dsimp [t]; positivity)
    have hK : 0 ≤ K := by
      change 0 ≤ (k : ℝ)
      exact_mod_cast hk.le
    simpa only [mul_zero, zero_mul] using mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hK) ht
  let square : ℕ → ℝ := fun x => (q * (f x - μ) + 2*K*(b x - q))^2
  have hsq := positive ps valid square (fun x => sq_nonneg _)
  have expand : square = fun x =>
      q^2 * g x + (-2*q^2*(μ+2*K)) * f x + (4*K*q) * t x +
      (4*K^2-4*K*q*(μ+K)) * b x + (q^2*(μ+2*K)^2-4*K^2*q) := by
    funext x
    by_cases hx : x ≤ k
    · simp [square, f, g, t, b, hx]
      ring
    · have hmin : min (x : ℝ) (k : ℝ) = (k : ℝ) :=
        min_eq_right (by exact_mod_cast (le_of_not_ge hx))
      simp [square, f, g, t, b, hx, hmin, K]
      ring
  rw [expand, affine] at hsq
  change 0 ≤ q^2 * trialMean ps g + (-2*q^2*(μ+2*K))*μ +
    (4*K*q)*trialMean ps t + (4*K^2-4*K*q*(μ+K))*q +
    (q^2*(μ+2*K)^2-4*K^2*q) at hsq
  have moment : trialMean ps g ≤ μ^2 + μ := second_moment ps valid
  apply le_of_mul_le_mul_left (a := q) _ hpos
  nlinarith only [hsq, mul_nonneg (sq_nonneg q) (sub_nonneg.mpr moment)]

/-- At the cap and overflow level specified in the question, independent trials
retain strictly more than three quarters of a positive mean. -/
theorem cap_four (ps : List ℝ) (valid : ∀ p ∈ ps, p ∈ Set.Icc (0 : ℝ) 1)
    (hm : 0 < trialMean ps (fun x => (x : ℝ)))
    (ht : trialMean ps (fun x => if 4 < x then (1 : ℝ) else 0) < 1/5) :
    3/4 * trialMean ps (fun x => (x : ℝ)) <
      trialMean ps (fun x => (min x 4 : ℕ)) := by
  let b : ℕ → ℝ := fun x => if x ≤ 4 then 1 else 0
  have comp : (fun x : ℕ => if 4 < x then (1 : ℝ) else 0) =
      fun x => (-1 : ℝ)*b x + 0*b x + 0*b x + 0*b x + 1 := by
    funext x
    by_cases hx : x ≤ 4 <;> simp [b, hx]
  rw [comp, affine] at ht
  have hq : 4/5 < trialMean ps b := by linarith
  have h := independent_bound ps valid 4 (by decide)
  change (4*(4:ℝ)-1)*trialMean ps b*trialMean ps (fun x => (x : ℝ)) ≤
      4*4*trialMean ps (fun x => (min x 4 : ℕ)) at h
  nlinarith only [h, mul_pos (sub_pos.mpr hq) hm]

end OMA.TruncatedBernoulli
