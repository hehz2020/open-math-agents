import OMAStatements.S_mo_361305

open ContinuousMap Filter Topology

-- With a uniformity inducing the topology of Y, convergence on compact sets
-- respects pairing. Postcomposition by multiplication or inversion is continuous.
theorem OMA.solution : type_of% @OMA.S_mo_361305.main := by
  intro X Y _ _ _ _
  let : UniformSpace Y := IsTopologicalGroup.rightUniformSpace Y
  have pair : Continuous (fun p : C(X, Y) × C(X, Y) => p.1.prodMk p.2) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨f, g⟩
    rw [ContinuousAt, tendsto_iff_forall_isCompact_tendstoUniformlyOn, nhds_prod_eq]
    intro K hK
    exact (tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp Filter.tendsto_id K hK).prodMk
      (tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp Filter.tendsto_id K hK)
  exact {
    continuous_mul := (continuous_postcomp (⟨_, continuous_mul⟩ : C(Y × Y, Y))).comp pair
    continuous_inv := continuous_postcomp (⟨_, continuous_inv⟩ : C(Y, Y)) }
