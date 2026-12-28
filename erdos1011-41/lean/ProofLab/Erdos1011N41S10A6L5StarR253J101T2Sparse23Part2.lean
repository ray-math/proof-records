import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse23_part8 : List Erdos1011Row := [⟨[(48, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (933, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse23_part8_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse23_part8 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [1813, 1814, 1824, 1825, 1830, 1835, 1844, 1855, 1870, 1879, 1897, 1924] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse23_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse23_part8, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse23_part8_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse23_part9 : List Erdos1011Row := [⟨[(16, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (964, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse23_part9_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse23_part9 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [1929, 1938, 1949, 1964, 1973, 1976, 1991, 2015, 2022, 2030, 2031, 2044] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse23_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse23_part9, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse23_part9_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse23_part10 : List Erdos1011Row := [⟨[(8, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse23_part10_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse23_part10 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [2055, 2060, 2083, 2096, 2123, 2154, 2155, 2168, 2169, 2185, 2216, 2234] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse23_part10_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse23_part10, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse23_part10_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse23_part11 : List Erdos1011Row := [⟨[(29, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse23_part11_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse23_part11 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [2240, 2258, 2266, 2296, 2319, 2332, 2359, 2378, 2400, 2412, 2438, 2461] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse23_part11_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse23_part11, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse23_part11_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse23_part8_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse23_part9_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse23_part10_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse23_part11_sub
end ProofLab.Erdos1011N41
