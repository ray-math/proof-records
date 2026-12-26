import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a6l5star_R127J101t2_sparse49_chunk2 : List Erdos1011Row :=
  [⟨[(35, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (589, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (660, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (660, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(677, (1 : Int)), (6, (-1 : Int)), (9, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(678, (1 : Int)), (16, (-1 : Int)), (19, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(680, (1 : Int)), (26, (-1 : Int)), (29, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(692, (1 : Int)), (46, (-1 : Int)), (49, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (708, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (708, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (710, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (724, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (740, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a6l5star_R127J101t2_sparse49_chunk2_eq : erdos1011LP_s10a6l5star_R127J101t2_sparse49_chunk2 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 73 19 2 127 101 2) [1055, 1066, 1087, 1099, 1115, 1131, 1197, 1207, 1211, 1212, 1216, 1230, 1234, 1238, 1250, 1251, 1262, 1267, 1275, 1281, 1287, 1288, 1297, 1314, 1322, 1329, 1344, 1352, 1363, 1372, 1380, 1386] := by
  decide +kernel

theorem erdos1011LP_s10a6l5star_R127J101t2_sparse49_chunk2_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t2_sparse49_chunk2) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 := by
  rw [erdos1011LP_s10a6l5star_R127J101t2_sparse49_chunk2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
