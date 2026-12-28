import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part8 : List Erdos1011Row := [⟨[(45, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(940, (1 : Int)), (36, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part8_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part8 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 2) [1890, 1901, 1943, 1944, 1945, 1951, 1955, 2069, 2075, 2117, 2133, 2155] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part8, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part8_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part9 : List Erdos1011Row := [⟨[(19, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part9_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part9 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 2) [2157, 2181, 2182, 2187, 2209, 2210, 2216, 2217, 2218, 2220, 2221, 2222] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part9, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part9_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part10 : List Erdos1011Row := [⟨[(3, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1097, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (1101, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (1101, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (1102, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (1110, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (1112, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part10_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part10 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 2) [2305, 2353, 2369, 2447, 2452, 2590, 2604, 2619, 2626, 2648, 2685, 2707] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part10_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part10, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part10_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part11 : List Erdos1011Row := [⟨[(486, (1 : Int)), (492, (1 : Int)), (500, (1 : Int)), (742, (1 : Int)), (748, (1 : Int)), (756, (1 : Int)), (870, (1 : Int)), (876, (1 : Int)), (884, (1 : Int)), (998, (3 : Int)), (1004, (3 : Int)), (1012, (3 : Int)), (1097, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-8 : Int)⟩,
    ⟨[(5, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part11_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part11 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 2) [2839, 2954, 2955, 2956, 2957, 2959] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part11_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part11, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part11_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part8_sub
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part9_sub
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part10_sub
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part11_sub
end ProofLab.Erdos1011N41
