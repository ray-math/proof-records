import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a5l5_R253J101t3_sparse1_chunk6 : List Erdos1011Row :=
  [⟨[(1588, (1 : Int)), (564, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1590, (1 : Int)), (566, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1592, (1 : Int)), (568, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1605, (1 : Int)), (581, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1620, (1 : Int)), (596, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1677, (1 : Int)), (653, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1709, (1 : Int)), (685, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1741, (1 : Int)), (717, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1769, (1 : Int)), (745, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1784, (1 : Int)), (760, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1797, (1 : Int)), (773, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1801, (1 : Int)), (777, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1805, (1 : Int)), (781, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1812, (1 : Int)), (788, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1814, (1 : Int)), (790, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1816, (1 : Int)), (792, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1829, (1 : Int)), (805, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1833, (1 : Int)), (809, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1837, (1 : Int)), (813, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1844, (1 : Int)), (820, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1846, (1 : Int)), (822, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1848, (1 : Int)), (824, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1861, (1 : Int)), (837, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1876, (1 : Int)), (852, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1933, (1 : Int)), (909, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1965, (1 : Int)), (941, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2025, (1 : Int)), (1001, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2040, (1 : Int)), (1016, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2053, (1 : Int)), (1029, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2068, (1 : Int)), (1044, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2085, (1 : Int)), (1061, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2100, (1 : Int)), (1076, (1 : Int))], none, some (1 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a5l5_R253J101t3_sparse1_chunk6_eq : erdos1011LP_s10a5l5_R253J101t3_sparse1_chunk6 = erdos1011LPSelectRows (erdos1011LPRows 10 5 5 73 21 0 253 101 3) [3704, 3705, 3706, 3708, 3712, 3730, 3741, 3752, 3761, 3767, 3769, 3772, 3774, 3776, 3777, 3778, 3780, 3783, 3785, 3787, 3788, 3789, 3791, 3795, 3813, 3824, 3839, 3845, 3847, 3851, 3853, 3857] := by
  decide +kernel

theorem erdos1011LP_s10a5l5_R253J101t3_sparse1_chunk6_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a5l5_R253J101t3_sparse1_chunk6) :
    r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 3 := by
  rw [erdos1011LP_s10a5l5_R253J101t3_sparse1_chunk6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
