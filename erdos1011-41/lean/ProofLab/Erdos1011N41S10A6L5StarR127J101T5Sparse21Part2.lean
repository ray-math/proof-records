import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part8 : List Erdos1011Row := [⟨[(708, (1 : Int)), (56, (-1 : Int)), (59, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (710, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part8_eq : erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part8 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 5) [1285, 1298, 1314, 1317, 1323, 1329, 1341, 1359, 1386, 1387, 1403, 1405] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part8, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part8_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part9 : List Erdos1011Row := [⟨[(47, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part9_eq : erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part9 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 5) [1419, 1421, 1448, 1465, 1468, 1473, 1480, 1492, 1509, 1559, 1574, 1635] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part9, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part9_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part10 : List Erdos1011Row := [⟨[(16, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part10_eq : erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part10 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 5) [1644, 1657, 1660, 1669, 1673, 1681, 1692, 1710, 1737, 1773, 1774, 1788] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part10_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part10, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part10_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part11 : List Erdos1011Row := [⟨[(39, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part11_eq : erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part11 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 5) [1789, 1792, 1808, 1835, 1855, 1860, 1867, 1879, 1896, 1946, 1949, 1961] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part11_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part11, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part11_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part8_sub
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part9_sub
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part10_sub
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part11_sub
end ProofLab.Erdos1011N41
