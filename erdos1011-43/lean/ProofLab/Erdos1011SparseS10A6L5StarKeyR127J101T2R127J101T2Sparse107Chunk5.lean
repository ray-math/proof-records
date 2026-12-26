import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a6l5star_R127J101t2_sparse107_chunk5 : List Erdos1011Row :=
  [⟨[(1300, (1 : Int)), (276, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1302, (1 : Int)), (278, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1304, (1 : Int)), (280, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1317, (1 : Int)), (293, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1321, (1 : Int)), (297, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1325, (1 : Int)), (301, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1334, (1 : Int)), (310, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1349, (1 : Int)), (325, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1350, (1 : Int)), (326, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1353, (1 : Int)), (329, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1356, (1 : Int)), (332, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1357, (1 : Int)), (333, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1358, (1 : Int)), (334, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1364, (1 : Int)), (340, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1366, (1 : Int)), (342, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1368, (1 : Int)), (344, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1453, (1 : Int)), (429, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1485, (1 : Int)), (461, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1513, (1 : Int)), (489, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1541, (1 : Int)), (517, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1545, (1 : Int)), (521, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1549, (1 : Int)), (525, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1556, (1 : Int)), (532, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1558, (1 : Int)), (534, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1560, (1 : Int)), (536, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1573, (1 : Int)), (549, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1577, (1 : Int)), (553, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1581, (1 : Int)), (557, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1590, (1 : Int)), (566, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1605, (1 : Int)), (581, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1606, (1 : Int)), (582, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1609, (1 : Int)), (585, (1 : Int))], none, some (1 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a6l5star_R127J101t2_sparse107_chunk5_eq : erdos1011LP_s10a6l5star_R127J101t2_sparse107_chunk5 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 73 19 2 127 101 2) [4095, 4096, 4097, 4099, 4102, 4104, 4107, 4110, 4111, 4113, 4114, 4115, 4116, 4117, 4118, 4119, 4148, 4159, 4168, 4176, 4179, 4181, 4183, 4184, 4185, 4187, 4190, 4192, 4195, 4198, 4199, 4201] := by
  decide +kernel

theorem erdos1011LP_s10a6l5star_R127J101t2_sparse107_chunk5_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t2_sparse107_chunk5) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 := by
  rw [erdos1011LP_s10a6l5star_R127J101t2_sparse107_chunk5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
