import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a6l5star_R127J101t3_sparse34_chunk7 : List Erdos1011Row :=
  [⟨[(1430, (1 : Int)), (406, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1453, (1 : Int)), (429, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1478, (1 : Int)), (454, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1484, (1 : Int)), (460, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1485, (1 : Int)), (461, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1486, (1 : Int)), (462, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1494, (1 : Int)), (470, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1549, (1 : Int)), (525, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1558, (1 : Int)), (534, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1581, (1 : Int)), (557, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1606, (1 : Int)), (582, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1612, (1 : Int)), (588, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1613, (1 : Int)), (589, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1614, (1 : Int)), (590, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1622, (1 : Int)), (598, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1645, (1 : Int)), (621, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1656, (1 : Int)), (632, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1669, (1 : Int)), (645, (1 : Int))], none, some (1 : Int)⟩,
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
    ⟨[(1720, (1 : Int)), (696, (1 : Int))], none, some (1 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a6l5star_R127J101t3_sparse34_chunk7_eq : erdos1011LP_s10a6l5star_R127J101t3_sparse34_chunk7 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 73 19 2 127 101 3) [4140, 4148, 4155, 4158, 4159, 4160, 4162, 4181, 4184, 4192, 4199, 4202, 4203, 4204, 4206, 4214, 4218, 4220, 4221, 4222, 4223, 4224, 4225, 4226, 4227, 4228, 4229, 4231, 4233, 4234, 4236, 4240] := by
  decide +kernel

theorem erdos1011LP_s10a6l5star_R127J101t3_sparse34_chunk7_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t3_sparse34_chunk7) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 := by
  rw [erdos1011LP_s10a6l5star_R127J101t3_sparse34_chunk7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
