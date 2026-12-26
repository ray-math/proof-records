import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a5l5_R127J101t3_sparse0_chunk1 : List Erdos1011Row :=
  [⟨[(7, (1 : Int)), (297, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (300, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (301, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (325, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (326, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (328, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (332, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (361, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (365, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (376, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (389, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (390, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (404, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (408, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (421, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (422, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (425, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (429, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (436, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a5l5_R127J101t3_sparse0_chunk1_eq : erdos1011LP_s10a5l5_R127J101t3_sparse0_chunk1 = erdos1011LPSelectRows (erdos1011LPRows 10 5 5 73 21 0 127 101 3) [390, 397, 401, 411, 417, 439, 446, 453, 459, 471, 477, 493, 511, 533, 538, 553, 560, 564, 575, 579, 581, 593, 597, 599, 611, 617, 621, 632, 636, 643, 650, 654] := by
  decide +kernel

theorem erdos1011LP_s10a5l5_R127J101t3_sparse0_chunk1_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a5l5_R127J101t3_sparse0_chunk1) :
    r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 := by
  rw [erdos1011LP_s10a5l5_R127J101t3_sparse0_chunk1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
