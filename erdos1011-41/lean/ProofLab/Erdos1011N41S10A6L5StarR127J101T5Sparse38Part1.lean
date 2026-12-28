import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part4 : List Erdos1011Row := [⟨[(27, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (550, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part4_eq : erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part4 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 5) [841, 858, 916, 938, 941, 948, 960, 977, 1008, 1017, 1031, 1036] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part4, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part5 : List Erdos1011Row := [⟨[(8, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (589, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (621, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(648, (1 : Int)), (25, (-1 : Int)), (29, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(652, (1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part5_eq : erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part5 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 5) [1043, 1046, 1051, 1055, 1071, 1087, 1109, 1110, 1154, 1181, 1192, 1200] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part5, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part6 : List Erdos1011Row := [⟨[(45, (1 : Int)), (660, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (660, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (660, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(676, (1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (710, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part6_eq : erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part6 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 5) [1211, 1212, 1213, 1228, 1237, 1252, 1259, 1266, 1277, 1302, 1320, 1327] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part6, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part6_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part7 : List Erdos1011Row := [⟨[(69, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(741, (1 : Int)), (7, (-1 : Int)), (9, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part7_eq : erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part7 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 5) [1338, 1349, 1367, 1381, 1386, 1387, 1401, 1406, 1407, 1410, 1421, 1468] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part7_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part7, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part7_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part4_sub
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part5_sub
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part6_sub
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part7_sub
end ProofLab.Erdos1011N41
