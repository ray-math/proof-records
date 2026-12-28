import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse40_part8 : List Erdos1011Row := [⟨[(19, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse40_part8_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse40_part8 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 2) [1791, 1792, 1793, 1797, 1804, 1892, 1955, 1966, 1986, 2075, 2091, 2120] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse40_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse40_part8, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse40_part8_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse40_part9 : List Erdos1011Row := [⟨[(19, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1097, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse40_part9_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse40_part9 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 2) [2157, 2159, 2160, 2182, 2203, 2211, 2222, 2356, 2452, 2468, 2498, 2591] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse40_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse40_part9, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse40_part9_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse40_part10 : List Erdos1011Row := [⟨[(36, (1 : Int)), (1101, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (1102, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1110, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(486, (2 : Int)), (492, (2 : Int)), (500, (2 : Int)), (742, (2 : Int)), (748, (2 : Int)), (756, (2 : Int)), (870, (2 : Int)), (876, (2 : Int)), (884, (2 : Int)), (998, (4 : Int)), (1004, (4 : Int)), (1006, (2 : Int)), (1012, (4 : Int)), (1014, (2 : Int)), (1097, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-4 : Int)⟩,
    ⟨[(5, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse40_part10_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse40_part10 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 2) [2626, 2648, 2689, 2818, 2954, 2955, 2956, 2957, 2959] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse40_part10_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse40_part10, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse40_part10_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse40_part11 : List Erdos1011Row := [⟨[(5, (-1 : Int)), (6, (-1 : Int)), (7, (-1 : Int)), (8, (-1 : Int)), (9, (-1 : Int)), (13, (-1 : Int)), (24, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int)), (150, (1 : Int)), (182, (1 : Int)), (214, (1 : Int)), (246, (1 : Int)), (278, (1 : Int)), (310, (1 : Int)), (342, (1 : Int)), (374, (1 : Int)), (406, (1 : Int)), (438, (1 : Int)), (470, (1 : Int)), (502, (1 : Int)), (534, (1 : Int)), (566, (1 : Int)), (598, (1 : Int)), (630, (1 : Int)), (662, (1 : Int)), (694, (1 : Int)), (726, (1 : Int)), (758, (1 : Int)), (790, (1 : Int)), (822, (1 : Int)), (854, (1 : Int)), (886, (1 : Int)), (918, (1 : Int)), (950, (1 : Int)), (982, (1 : Int)), (1014, (1 : Int)), (1046, (1 : Int)), (1078, (1 : Int)), (1110, (1 : Int))], none, some (30 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse40_part11_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse40_part11, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse40_part11,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 2, 1, 2, 0, 0, 0, 0, 0])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse40_part8_sub
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse40_part9_sub
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse40_part10_sub
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse40_part11_sub
end ProofLab.Erdos1011N41
