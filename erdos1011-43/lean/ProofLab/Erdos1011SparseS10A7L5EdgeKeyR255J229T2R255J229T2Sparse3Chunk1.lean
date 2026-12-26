import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a7l5edge_R255J229t2_sparse3_chunk1 : List Erdos1011Row :=
  [⟨[(17, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (358, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (364, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (372, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (614, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (616, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(617, (1 : Int)), (2, (-1 : Int)), (9, (-1 : Int)), (29, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (617, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (617, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (620, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (628, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(652, (1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(869, (1 : Int)), (8, (-1 : Int)), (9, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a7l5edge_R255J229t2_sparse3_chunk1_eq : erdos1011LP_s10a7l5edge_R255J229t2_sparse3_chunk1 = erdos1011LPSelectRows (erdos1011LPRows 10 5 7 73 15 1 255 229 2) [290, 332, 341, 342, 387, 399, 469, 484, 508, 516, 526, 1033, 1134, 1136, 1137, 1139, 1140, 1142, 1152, 1154, 1155, 1156, 1182, 1183, 1659, 1663, 1758, 1759, 1760, 1763, 1764, 1765] := by
  decide +kernel

theorem erdos1011LP_s10a7l5edge_R255J229t2_sparse3_chunk1_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a7l5edge_R255J229t2_sparse3_chunk1) :
    r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2 := by
  rw [erdos1011LP_s10a7l5edge_R255J229t2_sparse3_chunk1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
