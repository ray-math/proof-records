import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse6_part4 : List Erdos1011Row := [⟨[(8, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(660, (1 : Int)), (45, (-1 : Int)), (49, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(680, (1 : Int)), (26, (-1 : Int)), (29, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(684, (1 : Int)), (36, (-1 : Int)), (39, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(692, (1 : Int)), (46, (-1 : Int)), (49, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse6_part4_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse6_part4 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 2) [1033, 1036, 1037, 1101, 1154, 1200, 1228, 1239, 1257, 1263, 1307, 1350] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse6_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse6_part4, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse6_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse6_part5 : List Erdos1011Row := [⟨[(9, (1 : Int)), (741, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse6_part5_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse6_part5 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 2) [1373, 1376, 1377, 1378, 1391, 1392, 1410, 1458, 1500, 1552, 1594, 1624] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse6_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse6_part5, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse6_part5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse6_part6 : List Erdos1011Row := [⟨[(29, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(869, (1 : Int)), (8, (-1 : Int)), (9, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse6_part6_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse6_part6 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 2) [1647, 1663, 1727, 1758, 1759, 1760, 1763, 1765, 1778, 1779, 1797, 1845] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse6_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse6_part6, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse6_part6_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse6_part7 : List Erdos1011Row := [⟨[(15, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(998, (1 : Int)), (17, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse6_part7_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse6_part7 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 2) [1887, 1939, 1981, 2011, 2034, 2050, 2114, 2154, 2155, 2156, 2157, 2158] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse6_part7_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse6_part7, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse6_part7_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse6_part4_sub
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse6_part5_sub
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse6_part6_sub
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse6_part7_sub
end ProofLab.Erdos1011N41
