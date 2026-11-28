import OMAStatements.S_mo_288399
import Mathlib

/-!
MathOverflow 288399, Observation 2. The negative equicorrelation example
proposed in the question for its separate uniform bound also disproves the
column bound. Its full least eigenvalue is zero, and each deletion gives 1/2.
-/

open OMA.S_mo_288399

private noncomputable def triangle : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => if i = j then 1 else -(1 / 2)

private lemma triangle_quad (x : Fin 3 → ℝ) :
    quad triangle x =
      ((x 0 - x 1)^2 + (x 1 - x 2)^2 + (x 2 - x 0)^2) / 2 := by
  simp [quad, triangle, Fin.sum_univ_succ]
  ring

private lemma triangle_psd (x : Fin 3 → ℝ) : 0 ≤ quad triangle x := by
  rw [triangle_quad]
  positivity

private lemma triangle_min : LeastOn triangle (fun _ => True) 0 := by
  constructor
  · intro x _
    simpa using triangle_psd x
  · refine ⟨fun _ => 1, trivial, ?_, ?_⟩ <;>
      norm_num [normSq, triangle_quad, Fin.sum_univ_succ]

private lemma deleted_min (i : Fin 3) : LeastOn triangle (fun x => x i = 0) (1 / 2) := by
  constructor
  · intro x hx
    rw [triangle_quad]
    fin_cases i <;> norm_num [normSq, Fin.sum_univ_succ] at hx ⊢
    · change x 0 = 0 at hx
      rw [hx]
      nlinarith [sq_nonneg (x 1 - x 2)]
    · change x 1 = 0 at hx
      rw [hx]
      nlinarith [sq_nonneg (x 0 - x 2)]
    · change x 2 = 0 at hx
      rw [hx]
      nlinarith [sq_nonneg (x 0 - x 1)]
  · fin_cases i
    · have last : (![0, 1, 1] : Fin 3 → ℝ) 2 = 1 := rfl
      refine ⟨![0, 1, 1], rfl, ?_, ?_⟩ <;>
        norm_num [normSq, triangle_quad, Fin.sum_univ_succ, last]
    · have last : (![1, 0, 1] : Fin 3 → ℝ) 2 = 1 := rfl
      refine ⟨![1, 0, 1], rfl, ?_, ?_⟩ <;>
        norm_num [normSq, triangle_quad, Fin.sum_univ_succ, last]
    · have last : (![1, 1, 0] : Fin 3 → ℝ) 2 = 0 := rfl
      refine ⟨![1, 1, 0], rfl, ?_, ?_⟩ <;>
        norm_num [normSq, triangle_quad, Fin.sum_univ_succ, last]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_288399.main) := by
  intro claim
  have hs : triangle.IsSymm := by
    ext i j
    simp [Matrix.transpose_apply, triangle, eq_comm]
  obtain ⟨_, h⟩ := claim 3 (by decide) triangle hs (fun i => by simp [triangle])
    triangle_psd 0 (fun _ => 1 / 2) triangle_min deleted_min 0
  have hcol : (∑ k : Fin 3, if k = 0 then 0 else (triangle k 0)^2) = (1 / 2 : ℝ) := by
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    norm_num [triangle, Fin.sum_univ_succ, h20, h10]
  rw [hcol] at h
  have hlow : (1 : ℝ) ≤ Real.sqrt (1 / 2) := by
    calc
      (1 : ℝ) = (3 - 1) * (1 / 2 - 0) := by norm_num
      _ ≤ _ := h
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 2 by norm_num),
    sq_nonneg (Real.sqrt (1 / 2) - 1)]
