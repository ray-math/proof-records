import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse11_part8 : List Erdos1011Row := [⟨[(47, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse11_part8_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse11_part8 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [1549, 1608, 1638, 1639, 1649, 1653, 1657, 1660, 1670, 1671, 1702, 1740] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse11_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse11_part8, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse11_part8_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse11_part9 : List Erdos1011Row := [⟨[(49, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse11_part9_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse11_part9 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [1741, 1746, 1763, 1801, 1834, 1837, 1840, 1859, 1875, 1880, 1894, 1899] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse11_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse11_part9, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse11_part9_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse11_part10 : List Erdos1011Row := [⟨[(48, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(1006, (1 : Int)), (13, (-1 : Int)), (17, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (37, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse11_part10_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse11_part10 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [1915, 1916, 1924, 1925, 1935, 1936, 1940, 1952, 1977, 1978, 1982, 1985] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse11_part10_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse11_part10, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse11_part10_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse11_part11 : List Erdos1011Row := [⟨[(47, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse11_part11_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse11_part11 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [1989, 1996, 2000, 2011, 2012, 2028, 2036, 2070, 2071, 2090, 2104, 2132] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse11_part11_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse11_part11, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse11_part11_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse11_part8_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse11_part9_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse11_part10_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse11_part11_sub
end ProofLab.Erdos1011N41
