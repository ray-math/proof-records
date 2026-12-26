import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a7l5edge_R255J229t2_sparse4_chunk2 : List Erdos1011Row :=
  [⟨[(46, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩,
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
    ⟨[(35, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(684, (1 : Int)), (36, (-1 : Int)), (39, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(869, (1 : Int)), (8, (-1 : Int)), (9, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a7l5edge_R255J229t2_sparse4_chunk2_eq : erdos1011LP_s10a7l5edge_R255J229t2_sparse4_chunk2 = erdos1011LPSelectRows (erdos1011LPRows 10 5 7 73 15 1 255 229 2) [1105, 1134, 1136, 1137, 1139, 1140, 1142, 1152, 1154, 1155, 1156, 1183, 1184, 1195, 1206, 1208, 1239, 1240, 1252, 1263, 1331, 1352, 1403, 1414, 1483, 1501, 1576, 1597, 1659, 1701, 1730, 1758] := by
  decide +kernel

theorem erdos1011LP_s10a7l5edge_R255J229t2_sparse4_chunk2_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a7l5edge_R255J229t2_sparse4_chunk2) :
    r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2 := by
  rw [erdos1011LP_s10a7l5edge_R255J229t2_sparse4_chunk2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
