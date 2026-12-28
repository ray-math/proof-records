import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse65_part4 : List Erdos1011Row := [⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (645, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(756, (1 : Int)), (47, (-1 : Int)), (49, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse65_part4_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse65_part4 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [1164, 1165, 1175, 1193, 1386, 1387, 1401, 1402, 1403, 1418, 1419, 1433] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse65_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse65_part4, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse65_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse65_part5 : List Erdos1011Row := [⟨[(47, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (856, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse65_part5_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse65_part5 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [1503, 1514, 1525, 1597, 1608, 1619, 1726, 1742, 1758, 1788, 1792, 1800] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse65_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse65_part5, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse65_part5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse65_part6 : List Erdos1011Row := [⟨[(38, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse65_part6_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse65_part6 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [1802, 1806, 1808, 1811, 1867, 1879, 1897, 1900, 1961, 1976, 1983, 1984] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse65_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse65_part6, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse65_part6_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse65_part7 : List Erdos1011Row := [⟨[(49, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse65_part7_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse65_part7 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [1985, 1986, 1987, 1988, 1991, 2043, 2044, 2046, 2047, 2049, 2055, 2079] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse65_part7_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse65_part7, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse65_part7_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse65_part4_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse65_part5_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse65_part6_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse65_part7_sub
end ProofLab.Erdos1011N41
