import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a5l5_R253J101t2_sparse3_chunk2 : List Erdos1011Row :=
  [⟨[(15, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (404, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (408, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (425, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (436, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (453, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (453, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (454, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (454, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (456, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (456, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (468, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a5l5_R253J101t2_sparse3_chunk2_eq : erdos1011LP_s10a5l5_R253J101t2_sparse3_chunk2 = erdos1011LPSelectRows (erdos1011LPRows 10 5 5 73 21 0 253 101 2) [589, 596, 603, 610, 631, 646, 653, 660, 667, 676, 678, 681, 682, 690, 693, 698, 701, 704, 725, 737, 748, 759, 770, 771, 817, 818, 876, 887, 888, 898, 899, 909] := by
  decide +kernel

theorem erdos1011LP_s10a5l5_R253J101t2_sparse3_chunk2_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a5l5_R253J101t2_sparse3_chunk2) :
    r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 2 := by
  rw [erdos1011LP_s10a5l5_R253J101t2_sparse3_chunk2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
