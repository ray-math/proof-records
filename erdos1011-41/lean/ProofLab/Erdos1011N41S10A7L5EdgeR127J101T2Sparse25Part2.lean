import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse25_part8 : List Erdos1011Row := [⟨[(36, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse25_part8_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse25_part8 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 2) [1688, 1725, 1726, 1763, 1778, 1782, 1796, 1797, 1844, 1857, 1861, 1938] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse25_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse25_part8, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse25_part8_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse25_part9 : List Erdos1011Row := [⟨[(3, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse25_part9_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse25_part9 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 2) [1951, 1955, 2011, 2033, 2045, 2049, 2074, 2155, 2156, 2157, 2173, 2181] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse25_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse25_part9, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse25_part9_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse25_part10 : List Erdos1011Row := [⟨[(39, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse25_part10_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse25_part10 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 2) [2182, 2187, 2188, 2209, 2210, 2211, 2246, 2268, 2284, 2307, 2310, 2349] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse25_part10_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse25_part10, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse25_part10_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse25_part11 : List Erdos1011Row := [⟨[(7, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (1097, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (1101, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse25_part11_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse25_part11 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 2) [2388, 2410, 2426, 2449, 2452, 2490, 2527, 2535, 2536, 2567, 2589, 2622] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse25_part11_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse25_part11, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse25_part11_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse25_part8_sub
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse25_part9_sub
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse25_part10_sub
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse25_part11_sub
end ProofLab.Erdos1011N41
