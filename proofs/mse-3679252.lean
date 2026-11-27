import OMAStatements.S_mse_3679252

-- The open complement of a closed nowhere dense set has precisely that set as its frontier.
theorem OMA.solution : type_of% @OMA.S_mse_3679252.main := by
  intro X _ F hF hN
  refine ⟨Fᶜ, hF.isOpen_compl, ?_⟩
  rw [frontier_compl, hF.frontier_eq, hF.isNowhereDense_iff.mp hN, Set.sdiff_empty]
