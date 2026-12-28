import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part8 : List Erdos1011Row := [⟨[(15, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (933, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (933, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part8_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part8 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [1835, 1843, 1852, 1879, 1897, 1911, 1924, 1926, 1929, 1933, 1937, 1940] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part8, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part8_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part9 : List Erdos1011Row := [⟨[(9, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (964, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (964, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part9_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part9 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [1946, 1951, 1980, 1998, 2015, 2016, 2022, 2027, 2030, 2031, 2038, 2043] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part9, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part9_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part10 : List Erdos1011Row := [⟨[(68, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part10_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part10 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [2048, 2049, 2056, 2065, 2108, 2119, 2135, 2151, 2154, 2155, 2156, 2165] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part10_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part10, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part10_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part11 : List Erdos1011Row := [⟨[(78, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part11_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part11 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [2168, 2169, 2241, 2266, 2332, 2348, 2359, 2379, 2414, 2484, 2495, 2511] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part11_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part11, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part11_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part8_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part9_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part10_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part11_sub
end ProofLab.Erdos1011N41
