import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a6l5star_R127J101t3_sparse48_chunk7 : List Erdos1011Row :=
  [⟨[(1614, (1 : Int)), (590, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1622, (1 : Int)), (598, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1641, (1 : Int)), (617, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1645, (1 : Int)), (621, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1669, (1 : Int)), (645, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1673, (1 : Int)), (649, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1677, (1 : Int)), (653, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1701, (1 : Int)), (677, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1702, (1 : Int)), (678, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1704, (1 : Int)), (680, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1705, (1 : Int)), (681, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1708, (1 : Int)), (684, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1709, (1 : Int)), (685, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1710, (1 : Int)), (686, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1716, (1 : Int)), (692, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1718, (1 : Int)), (694, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1720, (1 : Int)), (696, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1732, (1 : Int)), (708, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1733, (1 : Int)), (709, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1734, (1 : Int)), (710, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1736, (1 : Int)), (712, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1737, (1 : Int)), (713, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1740, (1 : Int)), (716, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1741, (1 : Int)), (717, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1742, (1 : Int)), (718, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1748, (1 : Int)), (724, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1750, (1 : Int)), (726, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1752, (1 : Int)), (728, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1769, (1 : Int)), (745, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1773, (1 : Int)), (749, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1797, (1 : Int)), (773, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1801, (1 : Int)), (777, (1 : Int))], none, some (1 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a6l5star_R127J101t3_sparse48_chunk7_eq : erdos1011LP_s10a6l5star_R127J101t3_sparse48_chunk7 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 73 19 2 127 101 3) [4204, 4206, 4212, 4214, 4220, 4223, 4225, 4231, 4232, 4233, 4234, 4235, 4236, 4237, 4238, 4239, 4240, 4241, 4242, 4243, 4244, 4245, 4246, 4247, 4248, 4249, 4250, 4251, 4256, 4258, 4264, 4267] := by
  decide +kernel

theorem erdos1011LP_s10a6l5star_R127J101t3_sparse48_chunk7_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t3_sparse48_chunk7) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 := by
  rw [erdos1011LP_s10a6l5star_R127J101t3_sparse48_chunk7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
