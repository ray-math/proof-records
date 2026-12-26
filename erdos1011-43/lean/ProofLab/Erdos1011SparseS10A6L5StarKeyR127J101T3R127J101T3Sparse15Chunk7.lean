import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a6l5star_R127J101t3_sparse15_chunk7 : List Erdos1011Row :=
  [⟨[(2, (-1 : Int)), (13, (-1 : Int)), (19, (-1 : Int)), (39, (-1 : Int)), (45, (-1 : Int)), (46, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (58, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int)), (141, (1 : Int)), (173, (1 : Int)), (205, (1 : Int)), (237, (1 : Int)), (269, (1 : Int)), (301, (1 : Int)), (333, (1 : Int)), (365, (1 : Int)), (397, (1 : Int)), (429, (1 : Int)), (461, (1 : Int)), (493, (1 : Int)), (525, (1 : Int)), (557, (1 : Int)), (589, (1 : Int)), (632, (1 : Int)), (645, (1 : Int)), (648, (1 : Int)), (649, (1 : Int)), (653, (1 : Int)), (664, (1 : Int)), (677, (1 : Int)), (680, (1 : Int)), (681, (1 : Int)), (685, (1 : Int)), (696, (1 : Int)), (709, (1 : Int)), (712, (1 : Int)), (713, (1 : Int)), (717, (1 : Int)), (728, (1 : Int)), (741, (1 : Int)), (744, (1 : Int)), (745, (1 : Int)), (749, (1 : Int)), (760, (1 : Int)), (773, (1 : Int)), (776, (1 : Int)), (777, (1 : Int)), (781, (1 : Int)), (792, (1 : Int)), (805, (1 : Int)), (808, (1 : Int)), (809, (1 : Int)), (813, (1 : Int)), (824, (1 : Int)), (837, (1 : Int)), (840, (1 : Int)), (841, (1 : Int)), (845, (1 : Int)), (856, (1 : Int)), (869, (1 : Int)), (872, (1 : Int)), (873, (1 : Int)), (877, (1 : Int)), (888, (1 : Int)), (901, (1 : Int)), (904, (1 : Int)), (905, (1 : Int)), (909, (1 : Int)), (920, (1 : Int)), (933, (1 : Int)), (936, (1 : Int)), (937, (1 : Int)), (941, (1 : Int)), (952, (1 : Int)), (965, (1 : Int)), (968, (1 : Int)), (969, (1 : Int)), (973, (1 : Int)), (984, (1 : Int)), (997, (1 : Int)), (1000, (1 : Int)), (1001, (1 : Int)), (1005, (1 : Int)), (1016, (1 : Int)), (1029, (1 : Int)), (1032, (1 : Int)), (1033, (1 : Int)), (1037, (1 : Int)), (1048, (1 : Int)), (1061, (1 : Int)), (1064, (1 : Int)), (1065, (1 : Int)), (1069, (1 : Int)), (1080, (1 : Int)), (1093, (1 : Int)), (1096, (1 : Int))], none, some (87 : Int)⟩,
    ⟨[(1317, (1 : Int)), (293, (1 : Int))], none, some (1 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a6l5star_R127J101t3_sparse15_chunk7_eq : erdos1011LP_s10a6l5star_R127J101t3_sparse15_chunk7 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 73 19 2 127 101 3) [3101, 4099] := by
  decide +kernel

theorem erdos1011LP_s10a6l5star_R127J101t3_sparse15_chunk7_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t3_sparse15_chunk7) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 := by
  rw [erdos1011LP_s10a6l5star_R127J101t3_sparse15_chunk7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
