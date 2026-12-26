import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a6l5star_R127J101t2_sparse42_chunk6 : List Erdos1011Row :=
  [⟨[(1302, (1 : Int)), (278, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1336, (1 : Int)), (312, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1364, (1 : Int)), (340, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1366, (1 : Int)), (342, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1368, (1 : Int)), (344, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1430, (1 : Int)), (406, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1464, (1 : Int)), (440, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1492, (1 : Int)), (468, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1494, (1 : Int)), (470, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1496, (1 : Int)), (472, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1558, (1 : Int)), (534, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1592, (1 : Int)), (568, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1620, (1 : Int)), (596, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1622, (1 : Int)), (598, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1624, (1 : Int)), (600, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1641, (1 : Int)), (617, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1645, (1 : Int)), (621, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1656, (1 : Int)), (632, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1670, (1 : Int)), (646, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1672, (1 : Int)), (648, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1673, (1 : Int)), (649, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1676, (1 : Int)), (652, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1677, (1 : Int)), (653, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1678, (1 : Int)), (654, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1684, (1 : Int)), (660, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1686, (1 : Int)), (662, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1688, (1 : Int)), (664, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1701, (1 : Int)), (677, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1704, (1 : Int)), (680, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1705, (1 : Int)), (681, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1709, (1 : Int)), (685, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1716, (1 : Int)), (692, (1 : Int))], none, some (1 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a6l5star_R127J101t2_sparse42_chunk6_eq : erdos1011LP_s10a6l5star_R127J101t2_sparse42_chunk6 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 73 19 2 127 101 2) [4096, 4108, 4117, 4118, 4119, 4140, 4152, 4161, 4162, 4163, 4184, 4196, 4205, 4206, 4207, 4212, 4214, 4218, 4221, 4222, 4223, 4224, 4225, 4226, 4227, 4228, 4229, 4231, 4233, 4234, 4236, 4238] := by
  decide +kernel

theorem erdos1011LP_s10a6l5star_R127J101t2_sparse42_chunk6_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t2_sparse42_chunk6) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 := by
  rw [erdos1011LP_s10a6l5star_R127J101t2_sparse42_chunk6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
