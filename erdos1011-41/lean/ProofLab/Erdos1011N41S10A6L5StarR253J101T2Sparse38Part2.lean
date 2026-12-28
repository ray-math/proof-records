import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part8 : List Erdos1011Row := [⟨[(89, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part8_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part8 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [1790, 1800, 1802, 1803, 1804, 1806, 1810, 1811, 1812, 1813, 1815, 1832] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part8, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part8_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part9 : List Erdos1011Row := [⟨[(15, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (933, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (933, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part9_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part9 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [1835, 1839, 1846, 1857, 1886, 1904, 1923, 1924, 1929, 1937, 1945, 1946] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part9, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part9_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part10 : List Erdos1011Row := [⟨[(28, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (964, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part10_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part10 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [1948, 1973, 1991, 2005, 2014, 2025, 2030, 2031, 2036, 2047, 2063, 2106] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part10_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part10, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part10_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part11 : List Erdos1011Row := [⟨[(59, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part11_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part11 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [2117, 2133, 2149, 2154, 2156, 2166, 2169, 2170, 2238, 2272, 2342, 2353] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part11_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part11, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part11_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part8_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part9_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part10_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part11_sub
end ProofLab.Erdos1011N41
