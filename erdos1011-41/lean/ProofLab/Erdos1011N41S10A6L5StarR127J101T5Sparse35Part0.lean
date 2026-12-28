import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (4, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (15, (1 : Int)), (45, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(14, (1 : Int)), (16, (1 : Int)), (46, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(15, (1 : Int)), (19, (1 : Int)), (59, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(57, (1 : Int)), (68, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(58, (1 : Int)), (67, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(59, (1 : Int)), (67, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part0_eq : erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part0 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 5) [0, 15, 36, 49, 50, 57, 64, 85, 86, 129, 132, 135] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part0, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part1 : List Erdos1011Row := [⟨[(59, (1 : Int)), (68, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(59, (1 : Int)), (78, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(27, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (492, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part1_eq : erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part1 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 5) [136, 137, 452, 691, 693, 761, 775, 793, 794, 843, 933, 936] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part1, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part2 : List Erdos1011Row := [⟨[(57, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(648, (1 : Int)), (25, (-1 : Int)), (29, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(660, (1 : Int)), (45, (-1 : Int)), (49, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (677, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (677, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part2_eq : erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part2 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 5) [1011, 1031, 1034, 1043, 1046, 1047, 1049, 1050, 1181, 1210, 1232, 1233] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part2, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part3 : List Erdos1011Row := [⟨[(16, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(680, (1 : Int)), (26, (-1 : Int)), (29, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (680, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part3_eq : erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part3 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 5) [1235, 1238, 1240, 1250, 1251, 1317, 1319, 1386, 1387, 1401, 1419, 1420] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part3, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part0_sub
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part1_sub
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part2_sub
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part3_sub
end ProofLab.Erdos1011N41
