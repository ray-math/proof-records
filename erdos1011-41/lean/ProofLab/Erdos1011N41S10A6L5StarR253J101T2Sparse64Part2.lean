import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part8 : List Erdos1011Row := [⟨[(46, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part8_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part8 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [1282, 1329, 1359, 1360, 1374, 1386, 1401, 1406, 1482, 1498, 1510, 1516] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part8, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part8_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part9 : List Erdos1011Row := [⟨[(27, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part9_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part9 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [1522, 1524, 1581, 1586, 1604, 1607, 1616, 1695, 1702, 1710, 1736, 1737] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part9, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part9_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part10 : List Erdos1011Row := [⟨[(27, (1 : Int)), (856, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part10_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part10 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [1754, 1769, 1770, 1788, 1792, 1800, 1801, 1807, 1810, 1811, 1813, 1814] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part10_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part10, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part10_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part11 : List Erdos1011Row := [⟨[(3, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part11_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part11 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [1867, 1879, 1897, 1900, 1911, 1954, 1955, 1956, 1957, 1958, 1961, 1973] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part11_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part11, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part11_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part8_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part9_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part10_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part11_sub
end ProofLab.Erdos1011N41
