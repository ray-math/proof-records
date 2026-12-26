import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a6l5star_R509J229t2_sparse0_chunk1 : List Erdos1011Row :=
  [⟨[(7, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (358, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (361, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (392, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (404, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (408, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (424, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (425, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (436, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (456, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (468, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (488, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (489, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (520, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (552, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a6l5star_R509J229t2_sparse0_chunk1_eq : erdos1011LP_s10a6l5star_R509J229t2_sparse0_chunk1 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 73 19 2 509 229 2) [449, 452, 455, 494, 518, 523, 557, 562, 586, 590, 598, 614, 619, 643, 647, 655, 680, 688, 727, 733, 746, 765, 770, 794, 798, 806, 831, 839, 878, 885, 897, 925] := by
  decide +kernel

theorem erdos1011LP_s10a6l5star_R509J229t2_sparse0_chunk1_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R509J229t2_sparse0_chunk1) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 509 229 2 := by
  rw [erdos1011LP_s10a6l5star_R509J229t2_sparse0_chunk1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
