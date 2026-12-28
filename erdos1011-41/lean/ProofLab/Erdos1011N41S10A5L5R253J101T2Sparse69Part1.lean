import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part4 : List Erdos1011Row := [⟨[(15, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (425, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (453, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (454, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (456, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part4_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part4 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [589, 600, 632, 646, 657, 678, 681, 692, 701, 704, 725, 743] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part4, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part5 : List Erdos1011Row := [⟨[(78, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (489, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (518, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (520, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (550, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (552, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part5_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part5 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [772, 779, 835, 840, 848, 882, 889, 900, 906, 929, 934, 942] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part5, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part6 : List Erdos1011Row := [⟨[(67, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(580, (1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (58, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(616, (1 : Int)), (29, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part6_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part6 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [976, 983, 1000, 1008, 1034, 1040, 1054, 1055, 1056, 1057, 1067, 1075] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part6, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part6_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part7 : List Erdos1011Row := [⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(644, (1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (676, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (709, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (710, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part7_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part7 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [1089, 1094, 1101, 1120, 1139, 1150, 1159, 1177, 1192, 1203, 1224, 1231] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part7_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part7, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part7_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part4_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part5_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part6_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part7_sub
end ProofLab.Erdos1011N41
