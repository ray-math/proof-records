import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part12 : List Erdos1011Row := [⟨[(36, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part12_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part12 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [1567, 1576, 1586, 1589, 1604, 1648, 1686, 1688, 1695, 1709, 1724, 1731] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part12_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part12, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part12_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part13 : List Erdos1011Row := [⟨[(45, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (856, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part13_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part13 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [1740, 1745, 1747, 1754, 1769, 1770, 1788, 1789, 1790, 1801, 1802, 1803] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part13_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part13, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part13_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part14 : List Erdos1011Row := [⟨[(49, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part14_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part14 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [1807, 1808, 1810, 1812, 1813, 1814, 1815, 1879, 1889, 1897, 1900, 1911] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part14_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part14, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part14_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part15 : List Erdos1011Row := [⟨[(3, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part15_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part15 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [1961, 1965, 1973, 1976, 1983, 1984, 1985, 1986, 1987, 1988, 1991, 2030] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part15_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part15, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part15_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part12_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part13_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part14_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part15_sub
end ProofLab.Erdos1011N41
