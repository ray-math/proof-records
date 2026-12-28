import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part4 : List Erdos1011Row := [⟨[(67, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (425, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (453, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (453, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part4_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part4 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [523, 542, 543, 544, 548, 550, 574, 600, 631, 657, 678, 679] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part4, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part5 : List Erdos1011Row := [⟨[(15, (1 : Int)), (454, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (456, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part5_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part5 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [681, 690, 698, 701, 703, 704, 743, 744, 770, 771, 772, 894] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part5, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part6 : List Erdos1011Row := [⟨[(16, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (613, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(616, (1 : Int)), (29, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(628, (1 : Int)), (49, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(644, (1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (644, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(646, (1 : Int)), (15, (-1 : Int)), (19, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part6_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part6 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [988, 994, 1072, 1075, 1089, 1090, 1091, 1096, 1101, 1102, 1107, 1120] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part6, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part6_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part7 : List Erdos1011Row := [⟨[(652, (1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(676, (1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (709, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (709, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part7_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part7 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [1122, 1135, 1137, 1149, 1158, 1167, 1177, 1196, 1206, 1207, 1224, 1225] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part7_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part7, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part7_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part4_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part5_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part6_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part7_sub
end ProofLab.Erdos1011N41
