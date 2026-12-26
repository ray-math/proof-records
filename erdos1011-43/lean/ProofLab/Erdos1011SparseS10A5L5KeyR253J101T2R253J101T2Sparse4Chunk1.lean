import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a5l5_R253J101t2_sparse4_chunk1 : List Erdos1011Row :=
  [⟨[(3, (1 : Int)), (301, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (308, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (326, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (328, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (332, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (340, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (340, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (425, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (425, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (453, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (453, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (454, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (456, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a5l5_R253J101t2_sparse4_chunk1_eq : erdos1011LP_s10a5l5_R253J101t2_sparse4_chunk1 = erdos1011LPSelectRows (erdos1011LPRows 10 5 5 73 21 0 253 101 2) [399, 411, 415, 422, 426, 429, 446, 451, 459, 472, 474, 493, 500, 501, 512, 517, 544, 550, 572, 575, 589, 600, 629, 631, 646, 657, 676, 678, 681, 693, 698, 703] := by
  decide +kernel

theorem erdos1011LP_s10a5l5_R253J101t2_sparse4_chunk1_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a5l5_R253J101t2_sparse4_chunk1) :
    r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 2 := by
  rw [erdos1011LP_s10a5l5_R253J101t2_sparse4_chunk1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
