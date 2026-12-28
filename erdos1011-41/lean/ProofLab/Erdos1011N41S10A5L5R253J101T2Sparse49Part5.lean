import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part20 : List Erdos1011Row := [⟨[(1805, (1 : Int)), (781, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1806, (1 : Int)), (782, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1830, (1 : Int)), (806, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1832, (1 : Int)), (808, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1833, (1 : Int)), (809, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1836, (1 : Int)), (812, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1837, (1 : Int)), (813, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1838, (1 : Int)), (814, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1844, (1 : Int)), (820, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1846, (1 : Int)), (822, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1848, (1 : Int)), (824, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1860, (1 : Int)), (836, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part20_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part20 = erdos1011LPSelectRows (coverPreRows 10 5 253 2 (erdos1011CapUniverse 10 5 5) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 5 253)) [169, 170, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part20_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part20, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part20_eq] at hr
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part21 : List Erdos1011Row := [⟨[(1861, (1 : Int)), (837, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1862, (1 : Int)), (838, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1864, (1 : Int)), (840, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1868, (1 : Int)), (844, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1876, (1 : Int)), (852, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1897, (1 : Int)), (873, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1901, (1 : Int)), (877, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1925, (1 : Int)), (901, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1929, (1 : Int)), (905, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1932, (1 : Int)), (908, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1933, (1 : Int)), (909, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1934, (1 : Int)), (910, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part21_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part21 = erdos1011LPSelectRows (coverPreRows 10 5 253 2 (erdos1011CapUniverse 10 5 5) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 5 253)) [186, 187, 188, 189, 190, 195, 197, 203, 206, 207, 208, 209] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part21_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part21, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part21_eq] at hr
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part22 : List Erdos1011Row := [⟨[(1958, (1 : Int)), (934, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1960, (1 : Int)), (936, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1961, (1 : Int)), (937, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1964, (1 : Int)), (940, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1965, (1 : Int)), (941, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1966, (1 : Int)), (942, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1972, (1 : Int)), (948, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1974, (1 : Int)), (950, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1976, (1 : Int)), (952, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1988, (1 : Int)), (964, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1989, (1 : Int)), (965, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1990, (1 : Int)), (966, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part22_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part22 = erdos1011LPSelectRows (coverPreRows 10 5 253 2 (erdos1011CapUniverse 10 5 5) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 5 253)) [215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part22_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part22, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part22_eq] at hr
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part23 : List Erdos1011Row := [⟨[(1992, (1 : Int)), (968, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1996, (1 : Int)), (972, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2004, (1 : Int)), (980, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2025, (1 : Int)), (1001, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2029, (1 : Int)), (1005, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2053, (1 : Int)), (1029, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2060, (1 : Int)), (1036, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2086, (1 : Int)), (1062, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2088, (1 : Int)), (1064, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2092, (1 : Int)), (1068, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2100, (1 : Int)), (1076, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2116, (1 : Int)), (1092, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part23_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part23 = erdos1011LPSelectRows (coverPreRows 10 5 253 2 (erdos1011CapUniverse 10 5 5) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 5 253)) [227, 228, 229, 234, 236, 242, 245, 249, 250, 251, 252, 253] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part23_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part23, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part23_eq] at hr
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part20_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part21_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part22_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part23_sub
end ProofLab.Erdos1011N41
