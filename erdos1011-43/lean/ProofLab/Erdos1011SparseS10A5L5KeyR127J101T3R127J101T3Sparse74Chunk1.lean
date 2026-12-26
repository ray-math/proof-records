import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a5l5_R127J101t3_sparse74_chunk1 : List Erdos1011Row :=
  [⟨[(18, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (492, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (524, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (621, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a5l5_R127J101t3_sparse74_chunk1_eq : erdos1011LP_s10a5l5_R127J101t3_sparse74_chunk1 = erdos1011LPSelectRows (erdos1011LPRows 10 5 5 73 21 0 127 101 3) [771, 785, 789, 805, 854, 857, 868, 879, 943, 946, 951, 962, 970, 1022, 1044, 1050, 1084, 1123, 1130, 1137, 1180, 1187, 1194, 1250, 1252, 1263, 1271, 1316, 1331, 1335, 1349, 1400] := by
  decide +kernel

theorem erdos1011LP_s10a5l5_R127J101t3_sparse74_chunk1_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a5l5_R127J101t3_sparse74_chunk1) :
    r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 := by
  rw [erdos1011LP_s10a5l5_R127J101t3_sparse74_chunk1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
