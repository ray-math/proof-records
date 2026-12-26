import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a5l5_R253J101t2_sparse4_chunk7 : List Erdos1011Row :=
  [⟨[(1486, (1 : Int)), (462, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1494, (1 : Int)), (470, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1513, (1 : Int)), (489, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1542, (1 : Int)), (518, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1544, (1 : Int)), (520, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1545, (1 : Int)), (521, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1550, (1 : Int)), (526, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1556, (1 : Int)), (532, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1558, (1 : Int)), (534, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1560, (1 : Int)), (536, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1574, (1 : Int)), (550, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1576, (1 : Int)), (552, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1577, (1 : Int)), (553, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1582, (1 : Int)), (558, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1588, (1 : Int)), (564, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1590, (1 : Int)), (566, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1592, (1 : Int)), (568, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1606, (1 : Int)), (582, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1608, (1 : Int)), (584, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1620, (1 : Int)), (596, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1678, (1 : Int)), (654, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1686, (1 : Int)), (662, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1710, (1 : Int)), (686, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1718, (1 : Int)), (694, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1742, (1 : Int)), (718, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1750, (1 : Int)), (726, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1769, (1 : Int)), (745, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1798, (1 : Int)), (774, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1800, (1 : Int)), (776, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1801, (1 : Int)), (777, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1806, (1 : Int)), (782, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1812, (1 : Int)), (788, (1 : Int))], none, some (1 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a5l5_R253J101t2_sparse4_chunk7_eq : erdos1011LP_s10a5l5_R253J101t2_sparse4_chunk7 = erdos1011LPSelectRows (erdos1011LPRows 10 5 5 73 21 0 253 101 2) [3670, 3672, 3678, 3687, 3688, 3689, 3692, 3693, 3694, 3695, 3698, 3699, 3700, 3703, 3704, 3705, 3706, 3709, 3710, 3712, 3731, 3733, 3742, 3744, 3753, 3755, 3761, 3770, 3771, 3772, 3775, 3776] := by
  decide +kernel

theorem erdos1011LP_s10a5l5_R253J101t2_sparse4_chunk7_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a5l5_R253J101t2_sparse4_chunk7) :
    r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 2 := by
  rw [erdos1011LP_s10a5l5_R253J101t2_sparse4_chunk7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
