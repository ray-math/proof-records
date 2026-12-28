import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse35_part8 : List Erdos1011Row := [⟨[(58, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (933, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse35_part8_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse35_part8 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [1695, 1696, 1702, 1705, 1740, 1751, 1760, 1762, 1774, 1779, 1788, 1789] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse35_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse35_part8, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse35_part8_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse35_part9 : List Erdos1011Row := [⟨[(9, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (964, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse35_part9_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse35_part9 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [1796, 1799, 1834, 1845, 1854, 1856, 1866, 1872, 1880, 1881, 1886, 1888] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse35_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse35_part9, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse35_part9_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse35_part10 : List Erdos1011Row := [⟨[(28, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse35_part10_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse35_part10 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [1893, 1894, 1899, 1915, 1926, 1937, 1938, 1940, 1952, 1955, 1982, 1983] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse35_part10_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse35_part10, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse35_part10_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse35_part11 : List Erdos1011Row := [⟨[(48, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(201, (2 : Int)), (366, (2 : Int)), (374, (2 : Int)), (393, (2 : Int)), (425, (2 : Int)), (453, (2 : Int)), (454, (2 : Int)), (456, (2 : Int)), (457, (4 : Int)), (486, (2 : Int)), (622, (2 : Int)), (630, (2 : Int)), (649, (2 : Int)), (681, (2 : Int)), (709, (2 : Int)), (710, (2 : Int)), (712, (2 : Int)), (713, (4 : Int)), (742, (2 : Int)), (873, (2 : Int)), (876, (2 : Int)), (878, (4 : Int)), (884, (2 : Int)), (886, (4 : Int)), (901, (2 : Int)), (902, (2 : Int)), (904, (2 : Int)), (905, (4 : Int)), (933, (2 : Int)), (934, (2 : Int)), (936, (2 : Int)), (937, (4 : Int)), (964, (2 : Int)), (965, (4 : Int)), (966, (4 : Int)), (968, (4 : Int)), (996, (2 : Int)), (998, (4 : Int)), (1006, (2 : Int)), (1014, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (36 : Int)⟩,
    ⟨[(366, (2 : Int)), (374, (2 : Int)), (457, (2 : Int)), (486, (2 : Int)), (622, (2 : Int)), (630, (2 : Int)), (713, (2 : Int)), (742, (2 : Int)), (876, (2 : Int)), (878, (4 : Int)), (884, (2 : Int)), (886, (4 : Int)), (905, (2 : Int)), (937, (2 : Int)), (965, (2 : Int)), (966, (2 : Int)), (968, (2 : Int)), (996, (2 : Int)), (998, (4 : Int)), (1006, (2 : Int)), (1014, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-8 : Int)⟩,
    ⟨[(5, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse35_part11_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse35_part11 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [2001, 2010, 2012, 2028, 2040, 2071, 2090, 2102, 2133, 2242, 2244, 2384] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse35_part11_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse35_part11, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse35_part11_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse35_part8_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse35_part9_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse35_part10_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse35_part11_sub
end ProofLab.Erdos1011N41
