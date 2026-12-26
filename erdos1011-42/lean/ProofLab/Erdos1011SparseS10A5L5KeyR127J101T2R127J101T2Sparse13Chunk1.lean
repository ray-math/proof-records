import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a5l5_R127J101t2_sparse13_chunk1 : List Erdos1011Row :=
  [⟨[(67, (1 : Int)), (552, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (580, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(613, (1 : Int)), (9, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(616, (1 : Int)), (29, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(644, (1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (709, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (712, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (740, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (776, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (805, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (808, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a5l5_R127J101t2_sparse13_chunk1_eq : erdos1011LP_s10a5l5_R127J101t2_sparse13_chunk1 = erdos1011LPSelectRows (erdos1011LPRows 10 5 5 73 21 0 127 101 2) [936, 942, 948, 988, 1013, 1019, 1024, 1045, 1046, 1071, 1075, 1094, 1101, 1120, 1177, 1224, 1238, 1247, 1310, 1317, 1328, 1332, 1343, 1345, 1346, 1349, 1373, 1387, 1400, 1447, 1467, 1481] := by
  decide +kernel

theorem erdos1011LP_s10a5l5_R127J101t2_sparse13_chunk1_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a5l5_R127J101t2_sparse13_chunk1) :
    r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 := by
  rw [erdos1011LP_s10a5l5_R127J101t2_sparse13_chunk1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
