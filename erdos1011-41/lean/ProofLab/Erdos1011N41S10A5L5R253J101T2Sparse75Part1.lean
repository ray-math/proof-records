import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse75_part4 : List Erdos1011Row := [⟨[(15, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse75_part4_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse75_part4 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [725, 728, 743, 771, 868, 876, 879, 894, 970, 976, 988, 1049] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse75_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse75_part4, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse75_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse75_part5 : List Erdos1011Row := [⟨[(29, (1 : Int)), (616, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (644, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(646, (1 : Int)), (15, (-1 : Int)), (19, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(652, (1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse75_part5_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse75_part5 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [1076, 1089, 1094, 1096, 1102, 1107, 1108, 1110, 1122, 1247, 1250, 1274] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse75_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse75_part5, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse75_part5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse75_part6 : List Erdos1011Row := [⟨[(17, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (804, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (804, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse75_part6_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse75_part6 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [1316, 1349, 1414, 1425, 1461, 1462, 1522, 1595, 1619, 1620, 1623, 1624] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse75_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse75_part6, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse75_part6_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse75_part7 : List Erdos1011Row := [⟨[(89, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse75_part7_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse75_part7 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [1625, 1638, 1652, 1653, 1657, 1660, 1663, 1704, 1721, 1729, 1732, 1747] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse75_part7_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse75_part7, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse75_part7_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse75_part4_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse75_part5_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse75_part6_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse75_part7_sub
end ProofLab.Erdos1011N41
