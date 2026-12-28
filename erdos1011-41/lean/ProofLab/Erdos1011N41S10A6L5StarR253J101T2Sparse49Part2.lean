import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part8 : List Erdos1011Row := [⟨[(57, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (804, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (804, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (804, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (872, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (872, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part8_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part8 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [1516, 1531, 1532, 1533, 1643, 1718, 1741, 1745, 1769, 1770, 1777, 1778] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part8, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part8_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part9 : List Erdos1011Row := [⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part9_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part9 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [1788, 1792, 1800, 1802, 1806, 1811, 1813, 1824, 1825, 1826, 1871, 1882] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part9, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part9_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part10 : List Erdos1011Row := [⟨[(15, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part10_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part10 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [1897, 1929, 1965, 1973, 1976, 1991, 1994, 2030, 2064, 2084, 2096, 2123] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part10_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part10, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part10_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part11 : List Erdos1011Row := [⟨[(46, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part11_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part11 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [2128, 2154, 2166, 2168, 2197, 2230, 2266, 2270, 2320, 2336, 2340, 2351] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part11_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part11, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part11_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part8_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part9_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part10_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part11_sub
end ProofLab.Erdos1011N41
