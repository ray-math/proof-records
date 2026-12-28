import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse5_part16 : List Erdos1011Row := [⟨[(1928, (1 : Int)), (904, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1929, (1 : Int)), (905, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1933, (1 : Int)), (909, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1944, (1 : Int)), (920, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1957, (1 : Int)), (933, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1960, (1 : Int)), (936, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1961, (1 : Int)), (937, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1965, (1 : Int)), (941, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1976, (1 : Int)), (952, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1989, (1 : Int)), (965, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1992, (1 : Int)), (968, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1993, (1 : Int)), (969, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse5_part16_eq : erdos1011LP_n41_s10a6l5star_R127J101t5_sparse5_part16 = erdos1011LPSelectRows (coverPreRows 10 5 127 5 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 127)) [235, 236, 238, 242, 244, 246, 247, 249, 253, 255, 257, 258] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse5_part16_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse5_part16, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t5_sparse5_part16_eq] at hr
  apply cover_into_rows (k := 3)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse5_part17 : List Erdos1011Row := [⟨[(1997, (1 : Int)), (973, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2008, (1 : Int)), (984, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2021, (1 : Int)), (997, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2024, (1 : Int)), (1000, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2025, (1 : Int)), (1001, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2029, (1 : Int)), (1005, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2040, (1 : Int)), (1016, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2053, (1 : Int)), (1029, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2056, (1 : Int)), (1032, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2057, (1 : Int)), (1033, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2061, (1 : Int)), (1037, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2072, (1 : Int)), (1048, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse5_part17_eq : erdos1011LP_n41_s10a6l5star_R127J101t5_sparse5_part17 = erdos1011LPSelectRows (coverPreRows 10 5 127 5 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 127)) [260, 264, 266, 268, 269, 271, 275, 277, 279, 280, 282, 286] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse5_part17_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse5_part17, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t5_sparse5_part17_eq] at hr
  apply cover_into_rows (k := 3)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse5_part18 : List Erdos1011Row := [⟨[(2085, (1 : Int)), (1061, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2088, (1 : Int)), (1064, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2089, (1 : Int)), (1065, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2093, (1 : Int)), (1069, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2104, (1 : Int)), (1080, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2117, (1 : Int)), (1093, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2120, (1 : Int)), (1096, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse5_part18_eq : erdos1011LP_n41_s10a6l5star_R127J101t5_sparse5_part18 = erdos1011LPSelectRows (coverPreRows 10 5 127 5 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 127)) [288, 290, 291, 293, 297, 299, 301] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse5_part18_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse5_part18, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t5_sparse5_part18_eq] at hr
  apply cover_into_rows (k := 3)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse5_part19 : List Erdos1011Row := [⟨[(1261, (-1 : Int)), (1293, (-1 : Int)), (1325, (-1 : Int)), (1357, (-1 : Int)), (1389, (-1 : Int)), (1421, (-1 : Int)), (1453, (-1 : Int)), (1485, (-1 : Int)), (1517, (-1 : Int)), (1549, (-1 : Int)), (1581, (-1 : Int)), (1613, (-1 : Int)), (1656, (-1 : Int)), (1669, (-1 : Int)), (1672, (-1 : Int)), (1673, (-1 : Int)), (1677, (-1 : Int)), (1688, (-1 : Int)), (1701, (-1 : Int)), (1704, (-1 : Int)), (1705, (-1 : Int)), (1709, (-1 : Int)), (1720, (-1 : Int)), (1733, (-1 : Int)), (1736, (-1 : Int)), (1737, (-1 : Int)), (1741, (-1 : Int)), (1752, (-1 : Int)), (1765, (-1 : Int)), (1768, (-1 : Int)), (1769, (-1 : Int)), (1773, (-1 : Int)), (1784, (-1 : Int)), (1797, (-1 : Int)), (1800, (-1 : Int)), (1801, (-1 : Int)), (1805, (-1 : Int)), (1816, (-1 : Int)), (1829, (-1 : Int)), (1832, (-1 : Int)), (1833, (-1 : Int)), (1837, (-1 : Int)), (1848, (-1 : Int)), (1861, (-1 : Int)), (1864, (-1 : Int)), (1865, (-1 : Int)), (1869, (-1 : Int)), (1880, (-1 : Int)), (1893, (-1 : Int)), (1896, (-1 : Int)), (1897, (-1 : Int)), (1901, (-1 : Int)), (1912, (-1 : Int)), (1925, (-1 : Int)), (1928, (-1 : Int)), (1929, (-1 : Int)), (1933, (-1 : Int)), (1944, (-1 : Int)), (1957, (-1 : Int)), (1960, (-1 : Int)), (1961, (-1 : Int)), (1965, (-1 : Int)), (1976, (-1 : Int)), (1989, (-1 : Int)), (1992, (-1 : Int)), (1993, (-1 : Int)), (1997, (-1 : Int)), (2008, (-1 : Int)), (2021, (-1 : Int)), (2024, (-1 : Int)), (2025, (-1 : Int)), (2029, (-1 : Int)), (2040, (-1 : Int)), (2053, (-1 : Int)), (2056, (-1 : Int)), (2057, (-1 : Int)), (2061, (-1 : Int)), (2072, (-1 : Int)), (2085, (-1 : Int)), (2088, (-1 : Int)), (2089, (-1 : Int)), (2093, (-1 : Int)), (2104, (-1 : Int)), (2117, (-1 : Int)), (2120, (-1 : Int)), (2, (-1 : Int)), (13, (-1 : Int)), (19, (-1 : Int)), (39, (-1 : Int)), (45, (-1 : Int)), (46, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (58, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int)), (141, (1 : Int)), (173, (1 : Int)), (205, (1 : Int))], none, some (2 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse5_part19_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse5_part19, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a6l5star_R127J101t5_sparse5_part19,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 3)
  apply cover_colour_mem (col := [0, 1, 0, 1, 2, 2, 2, 2, 2, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse5_part16_sub
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse5_part17_sub
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse5_part18_sub
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse5_part19_sub
end ProofLab.Erdos1011N41
