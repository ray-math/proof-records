import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a7l5edge_R255J229t2_sparse4_chunk5 : List Erdos1011Row :=
  [⟨[(1486, (1 : Int)), (462, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1494, (1 : Int)), (470, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1518, (1 : Int)), (494, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1526, (1 : Int)), (502, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1550, (1 : Int)), (526, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1558, (1 : Int)), (534, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1582, (1 : Int)), (558, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1590, (1 : Int)), (566, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1614, (1 : Int)), (590, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1622, (1 : Int)), (598, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1678, (1 : Int)), (654, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1686, (1 : Int)), (662, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1710, (1 : Int)), (686, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1718, (1 : Int)), (694, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1742, (1 : Int)), (718, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1750, (1 : Int)), (726, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1774, (1 : Int)), (750, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1782, (1 : Int)), (758, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1806, (1 : Int)), (782, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1814, (1 : Int)), (790, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1838, (1 : Int)), (814, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1846, (1 : Int)), (822, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1870, (1 : Int)), (846, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1878, (1 : Int)), (854, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1934, (1 : Int)), (910, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1942, (1 : Int)), (918, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1966, (1 : Int)), (942, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1974, (1 : Int)), (950, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1998, (1 : Int)), (974, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2006, (1 : Int)), (982, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2030, (1 : Int)), (1006, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2038, (1 : Int)), (1014, (1 : Int))], none, some (1 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a7l5edge_R255J229t2_sparse4_chunk5_eq : erdos1011LP_s10a7l5edge_R255J229t2_sparse4_chunk5 = erdos1011LPSelectRows (erdos1011LPRows 10 5 7 73 15 1 255 229 2) [4220, 4222, 4231, 4233, 4242, 4244, 4253, 4255, 4264, 4266, 4286, 4288, 4297, 4299, 4308, 4310, 4319, 4321, 4330, 4332, 4341, 4343, 4352, 4354, 4374, 4376, 4385, 4387, 4396, 4398, 4407, 4409] := by
  decide +kernel

theorem erdos1011LP_s10a7l5edge_R255J229t2_sparse4_chunk5_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a7l5edge_R255J229t2_sparse4_chunk5) :
    r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2 := by
  rw [erdos1011LP_s10a7l5edge_R255J229t2_sparse4_chunk5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
