import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse21_part4 : List Erdos1011Row := [⟨[(48, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse21_part4_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse21_part4 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [1806, 1807, 1810, 1814, 1815, 1824, 1825, 1851, 1852, 1946, 1951, 2022] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse21_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse21_part4, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse21_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse21_part5 : List Erdos1011Row := [⟨[(69, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse21_part5_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse21_part5 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [2027, 2030, 2031, 2044, 2049, 2056, 2065, 2154, 2155, 2156, 2166, 2167] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse21_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse21_part5, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse21_part5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse21_part6 : List Erdos1011Row := [⟨[(79, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(1006, (1 : Int)), (13, (-1 : Int)), (17, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (37, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(366, (2 : Int)), (374, (2 : Int)), (457, (2 : Int)), (486, (2 : Int)), (622, (2 : Int)), (630, (2 : Int)), (713, (2 : Int)), (742, (2 : Int)), (876, (2 : Int)), (878, (4 : Int)), (884, (2 : Int)), (886, (4 : Int)), (905, (2 : Int)), (937, (2 : Int)), (965, (2 : Int)), (966, (2 : Int)), (968, (2 : Int)), (969, (4 : Int)), (996, (2 : Int)), (998, (4 : Int)), (1006, (2 : Int)), (1014, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-4 : Int)⟩,
    ⟨[(5, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse21_part6_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse21_part6 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [2169, 2207, 2209, 2212, 2216, 2226, 2230, 2234, 2714, 2854, 2855, 2856] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse21_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse21_part6, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse21_part6_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse21_part7 : List Erdos1011Row := [⟨[(26, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse21_part7_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse21_part7 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [2857, 2858] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse21_part7_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse21_part7, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse21_part7_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse21_part4_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse21_part5_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse21_part6_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse21_part7_sub
end ProofLab.Erdos1011N41
