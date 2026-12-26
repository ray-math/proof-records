import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a6l5star_R127J101t2_sparse22_chunk1 : List Erdos1011Row :=
  [⟨[(648, (1 : Int)), (25, (-1 : Int)), (29, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (660, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (664, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(676, (1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (692, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (712, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (724, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (776, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a6l5star_R127J101t2_sparse22_chunk1_eq : erdos1011LP_s10a6l5star_R127J101t2_sparse22_chunk1 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 73 19 2 127 101 2) [1181, 1190, 1199, 1211, 1224, 1228, 1270, 1277, 1284, 1309, 1320, 1327, 1338, 1349, 1356, 1367, 1378, 1387, 1398, 1401, 1402, 1407, 1420, 1423, 1424, 1425, 1426, 1437, 1438, 1457, 1468, 1480] := by
  decide +kernel

theorem erdos1011LP_s10a6l5star_R127J101t2_sparse22_chunk1_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t2_sparse22_chunk1) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 := by
  rw [erdos1011LP_s10a6l5star_R127J101t2_sparse22_chunk1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
