import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a5l5_R127J101t4_sparse3_chunk3 : List Erdos1011Row :=
  [⟨[(7, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(613, (1 : Int)), (9, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(616, (1 : Int)), (29, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (621, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (628, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(630, (1 : Int)), (14, (-1 : Int)), (19, (-1 : Int)), (49, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(644, (1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(676, (1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (710, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a5l5_R127J101t4_sparse3_chunk3_eq : erdos1011LP_s10a5l5_R127J101t4_sparse3_chunk3 = erdos1011LPSelectRows (erdos1011LPRows 10 5 5 73 21 0 127 101 4) [1018, 1019, 1023, 1024, 1027, 1041, 1043, 1044, 1045, 1046, 1049, 1071, 1075, 1085, 1092, 1093, 1101, 1110, 1125, 1129, 1139, 1150, 1158, 1167, 1182, 1186, 1196, 1207, 1231, 1247, 1250, 1256] := by
  decide +kernel

theorem erdos1011LP_s10a5l5_R127J101t4_sparse3_chunk3_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a5l5_R127J101t4_sparse3_chunk3) :
    r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 := by
  rw [erdos1011LP_s10a5l5_R127J101t4_sparse3_chunk3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
