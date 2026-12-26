import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a6l5star_R127J101t2_sparse111_chunk1 : List Erdos1011Row :=
  [⟨[(7, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (589, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (660, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (660, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (677, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (680, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (680, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (740, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(741, (1 : Int)), (7, (-1 : Int)), (9, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (805, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a6l5star_R127J101t2_sparse111_chunk1_eq : erdos1011LP_s10a6l5star_R127J101t2_sparse111_chunk1 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 73 19 2 127 101 2) [950, 1008, 1036, 1042, 1069, 1211, 1212, 1232, 1240, 1241, 1314, 1380, 1381, 1387, 1395, 1402, 1406, 1413, 1414, 1415, 1416, 1419, 1437, 1438, 1442, 1464, 1482, 1536, 1558, 1576, 1634, 1656] := by
  decide +kernel

theorem erdos1011LP_s10a6l5star_R127J101t2_sparse111_chunk1_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t2_sparse111_chunk1) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 := by
  rw [erdos1011LP_s10a6l5star_R127J101t2_sparse111_chunk1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
