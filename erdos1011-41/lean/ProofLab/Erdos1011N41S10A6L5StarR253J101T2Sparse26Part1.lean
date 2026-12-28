import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse26_part4 : List Erdos1011Row := [⟨[(69, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(742, (1 : Int)), (17, (-1 : Int)), (19, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(748, (1 : Int)), (37, (-1 : Int)), (39, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (873, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse26_part4_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse26_part4 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [1320, 1385, 1387, 1400, 1437, 1439, 1783, 1788, 1789, 1801, 1803, 1806] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse26_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse26_part4, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse26_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse26_part5 : List Erdos1011Row := [⟨[(49, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (933, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse26_part5_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse26_part5 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [1807, 1808, 1811, 1812, 1815, 1830, 1835, 1844, 1851, 1852, 1926, 1933] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse26_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse26_part5, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse26_part5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse26_part6 : List Erdos1011Row := [⟨[(69, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (964, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse26_part6_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse26_part6 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [1940, 1951, 2016, 2027, 2030, 2031, 2038, 2049, 2065, 2154, 2155, 2165] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse26_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse26_part6, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse26_part6_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse26_part7 : List Erdos1011Row := [⟨[(89, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(366, (2 : Int)), (374, (2 : Int)), (457, (2 : Int)), (486, (2 : Int)), (622, (2 : Int)), (630, (2 : Int)), (713, (2 : Int)), (742, (2 : Int)), (876, (2 : Int)), (878, (4 : Int)), (884, (2 : Int)), (886, (4 : Int)), (905, (2 : Int)), (937, (2 : Int)), (965, (2 : Int)), (966, (2 : Int)), (968, (2 : Int)), (969, (4 : Int)), (996, (2 : Int)), (998, (4 : Int)), (1006, (2 : Int)), (1014, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-4 : Int)⟩,
    ⟨[(201, (1 : Int)), (366, (1 : Int)), (374, (1 : Int)), (393, (1 : Int)), (425, (1 : Int)), (453, (1 : Int)), (454, (1 : Int)), (456, (1 : Int)), (457, (3 : Int)), (486, (1 : Int)), (622, (1 : Int)), (630, (1 : Int)), (649, (1 : Int)), (681, (1 : Int)), (709, (1 : Int)), (710, (1 : Int)), (712, (1 : Int)), (713, (3 : Int)), (742, (1 : Int)), (873, (1 : Int)), (876, (1 : Int)), (878, (3 : Int)), (884, (1 : Int)), (886, (3 : Int)), (901, (1 : Int)), (902, (1 : Int)), (904, (1 : Int)), (905, (3 : Int)), (933, (1 : Int)), (934, (1 : Int)), (936, (1 : Int)), (937, (3 : Int)), (964, (1 : Int)), (965, (3 : Int)), (966, (3 : Int)), (968, (3 : Int)), (969, (5 : Int)), (996, (1 : Int)), (998, (3 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (15 : Int)⟩,
    ⟨[(366, (1 : Int)), (374, (1 : Int)), (457, (2 : Int)), (486, (1 : Int)), (622, (1 : Int)), (630, (1 : Int)), (713, (2 : Int)), (742, (1 : Int)), (876, (1 : Int)), (878, (3 : Int)), (884, (1 : Int)), (886, (3 : Int)), (905, (2 : Int)), (937, (2 : Int)), (965, (2 : Int)), (966, (2 : Int)), (968, (2 : Int)), (969, (4 : Int)), (996, (1 : Int)), (998, (3 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-8 : Int)⟩,
    ⟨[(5, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse26_part7_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse26_part7 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [2170, 2209, 2227, 2714, 2734, 2735, 2854, 2855, 2856, 2857, 2858, 2859] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse26_part7_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse26_part7, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse26_part7_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse26_part4_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse26_part5_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse26_part6_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse26_part7_sub
end ProofLab.Erdos1011N41
