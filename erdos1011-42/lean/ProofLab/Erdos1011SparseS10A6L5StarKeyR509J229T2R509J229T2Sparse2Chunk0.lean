import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a6l5star_R509J229t2_sparse2_chunk0 : List Erdos1011Row :=
  [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (13, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(3, (1 : Int)), (8, (1 : Int)), (38, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (47, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(45, (1 : Int)), (48, (1 : Int)), (58, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(58, (1 : Int)), (79, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(68, (1 : Int)), (79, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int)), (110, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (118, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (150, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (174, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (206, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (238, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (358, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (361, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (365, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (392, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a6l5star_R509J229t2_sparse2_chunk0_eq : erdos1011LP_s10a6l5star_R509J229t2_sparse2_chunk0 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 73 19 2 509 229 2) [0, 1, 19, 36, 64, 87, 102, 134, 139, 150, 153, 175, 182, 206, 213, 253, 266, 294, 300, 340, 351, 398, 410, 476, 497, 518, 523, 529, 557, 562, 569, 571] := by
  decide +kernel

theorem erdos1011LP_s10a6l5star_R509J229t2_sparse2_chunk0_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R509J229t2_sparse2_chunk0) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 509 229 2 := by
  rw [erdos1011LP_s10a6l5star_R509J229t2_sparse2_chunk0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
