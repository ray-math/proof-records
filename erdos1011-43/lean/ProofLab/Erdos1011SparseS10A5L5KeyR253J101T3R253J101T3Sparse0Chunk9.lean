import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a5l5_R253J101t3_sparse0_chunk9 : List Erdos1011Row :=
  [⟨[(1709, (1 : Int)), (685, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1716, (1 : Int)), (692, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1718, (1 : Int)), (694, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1720, (1 : Int)), (696, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1733, (1 : Int)), (709, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1737, (1 : Int)), (713, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1741, (1 : Int)), (717, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1748, (1 : Int)), (724, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1750, (1 : Int)), (726, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1752, (1 : Int)), (728, (1 : Int))], none, some (1 : Int)⟩,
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
    ⟨[(1893, (1 : Int)), (869, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1896, (1 : Int)), (872, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1897, (1 : Int)), (873, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1901, (1 : Int)), (877, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1912, (1 : Int)), (888, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1924, (1 : Int)), (900, (1 : Int))], none, some (1 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a5l5_R253J101t3_sparse0_chunk9_eq : erdos1011LP_s10a5l5_R253J101t3_sparse0_chunk9 = erdos1011LPSelectRows (erdos1011LPRows 10 5 5 73 21 0 253 101 3) [3741, 3743, 3744, 3745, 3747, 3750, 3752, 3754, 3755, 3756, 3761, 3767, 3769, 3772, 3774, 3776, 3777, 3778, 3780, 3783, 3785, 3787, 3788, 3789, 3791, 3795, 3797, 3799, 3800, 3802, 3806, 3807] := by
  decide +kernel

theorem erdos1011LP_s10a5l5_R253J101t3_sparse0_chunk9_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a5l5_R253J101t3_sparse0_chunk9) :
    r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 3 := by
  rw [erdos1011LP_s10a5l5_R253J101t3_sparse0_chunk9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
