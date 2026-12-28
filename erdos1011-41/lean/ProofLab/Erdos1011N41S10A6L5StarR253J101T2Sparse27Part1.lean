import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse27_part4 : List Erdos1011Row := [⟨[(68, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (628, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse27_part4_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse27_part4 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [694, 734, 761, 888, 982, 1111, 1116, 1159, 1160, 1162, 1164, 1165] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse27_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse27_part4, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse27_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse27_part5 : List Erdos1011Row := [⟨[(632, (1 : Int)), (24, (-1 : Int)), (29, (-1 : Int)), (49, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (644, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(646, (1 : Int)), (15, (-1 : Int)), (19, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(652, (1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(676, (1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (709, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse27_part5_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse27_part5 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [1167, 1172, 1177, 1190, 1192, 1207, 1216, 1228, 1248, 1266, 1277, 1295] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse27_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse27_part5, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse27_part5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse27_part6 : List Erdos1011Row := [⟨[(15, (1 : Int)), (710, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (710, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (712, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(756, (1 : Int)), (47, (-1 : Int)), (49, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse27_part6_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse27_part6 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [1297, 1302, 1309, 1320, 1349, 1367, 1386, 1388, 1401, 1402, 1403, 1418] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse27_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse27_part6, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse27_part6_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse27_part7 : List Erdos1011Row := [⟨[(47, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse27_part7_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse27_part7 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [1419, 1420, 1437, 1448, 1495, 1514, 1546, 1593, 1611, 1651, 1721, 1748] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse27_part7_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse27_part7, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse27_part7_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse27_part4_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse27_part5_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse27_part6_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse27_part7_sub
end ProofLab.Erdos1011N41
