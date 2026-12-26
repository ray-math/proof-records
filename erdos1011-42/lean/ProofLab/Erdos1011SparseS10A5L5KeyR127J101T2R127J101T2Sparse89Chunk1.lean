import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a5l5_R127J101t2_sparse89_chunk1 : List Erdos1011Row :=
  [⟨[(47, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (613, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (616, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(756, (1 : Int)), (47, (-1 : Int)), (49, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a5l5_R127J101t2_sparse89_chunk1_eq : erdos1011LP_s10a5l5_R127J101t2_sparse89_chunk1 = erdos1011LPSelectRows (erdos1011LPRows 10 5 5 73 21 0 127 101 2) [898, 909, 943, 946, 981, 992, 1003, 1021, 1045, 1062, 1072, 1076, 1094, 1096, 1249, 1250, 1317, 1331, 1347, 1348, 1363, 1394, 1433, 1444, 1455, 1491, 1493, 1527, 1538, 1549, 1567, 1592] := by
  decide +kernel

theorem erdos1011LP_s10a5l5_R127J101t2_sparse89_chunk1_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a5l5_R127J101t2_sparse89_chunk1) :
    r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 := by
  rw [erdos1011LP_s10a5l5_R127J101t2_sparse89_chunk1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
