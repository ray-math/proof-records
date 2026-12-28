import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R501J149t2_sparse19_part12 : List Erdos1011Row := [⟨[(1517, (1 : Int)), (493, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1518, (1 : Int)), (494, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1526, (1 : Int)), (502, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1548, (1 : Int)), (524, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1549, (1 : Int)), (525, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1550, (1 : Int)), (526, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1580, (1 : Int)), (556, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1582, (1 : Int)), (558, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1590, (1 : Int)), (566, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1645, (1 : Int)), (621, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1677, (1 : Int)), (653, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1718, (1 : Int)), (694, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R501J149t2_sparse19_part12_eq : erdos1011LP_n41_s10a5l7_R501J149t2_sparse19_part12 = erdos1011LPSelectRows (coverPreRows 10 7 501 2 (erdos1011CapUniverse 10 7 5) (erdos1011CandPairs 10 7) (erdos1011CoverCandidates 10 7 5 501)) [42, 43, 44, 46, 47, 48, 50, 51, 52, 59, 72, 80] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R501J149t2_sparse19_part12_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R501J149t2_sparse19_part12, r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R501J149t2_sparse19_part12_eq] at hr
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R501J149t2_sparse19_part13 : List Erdos1011Row := [⟨[(1772, (1 : Int)), (748, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1773, (1 : Int)), (749, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1774, (1 : Int)), (750, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1782, (1 : Int)), (758, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1797, (1 : Int)), (773, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1801, (1 : Int)), (777, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1804, (1 : Int)), (780, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1805, (1 : Int)), (781, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1806, (1 : Int)), (782, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1836, (1 : Int)), (812, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1838, (1 : Int)), (814, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1846, (1 : Int)), (822, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R501J149t2_sparse19_part13_eq : erdos1011LP_n41_s10a5l7_R501J149t2_sparse19_part13 = erdos1011LPSelectRows (coverPreRows 10 7 501 2 (erdos1011CapUniverse 10 7 5) (erdos1011CandPairs 10 7) (erdos1011CoverCandidates 10 7 5 501)) [87, 88, 89, 92, 96, 99, 100, 101, 102, 106, 107, 109] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R501J149t2_sparse19_part13_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R501J149t2_sparse19_part13, r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R501J149t2_sparse19_part13_eq] at hr
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R501J149t2_sparse19_part14 : List Erdos1011Row := [⟨[(1897, (1 : Int)), (873, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1901, (1 : Int)), (877, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1909, (1 : Int)), (885, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1910, (1 : Int)), (886, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1913, (1 : Int)), (889, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1925, (1 : Int)), (901, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1928, (1 : Int)), (904, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1929, (1 : Int)), (905, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1933, (1 : Int)), (909, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1974, (1 : Int)), (950, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2021, (1 : Int)), (997, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2025, (1 : Int)), (1001, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R501J149t2_sparse19_part14_eq : erdos1011LP_n41_s10a5l7_R501J149t2_sparse19_part14 = erdos1011LPSelectRows (coverPreRows 10 7 501 2 (erdos1011CapUniverse 10 7 5) (erdos1011CandPairs 10 7) (erdos1011CoverCandidates 10 7 5 501)) [115, 117, 120, 121, 123, 125, 127, 128, 130, 138, 141, 144] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R501J149t2_sparse19_part14_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R501J149t2_sparse19_part14, r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R501J149t2_sparse19_part14_eq] at hr
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R501J149t2_sparse19_part15 : List Erdos1011Row := [⟨[(2028, (1 : Int)), (1004, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2029, (1 : Int)), (1005, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2030, (1 : Int)), (1006, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2037, (1 : Int)), (1013, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2038, (1 : Int)), (1014, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2053, (1 : Int)), (1029, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2056, (1 : Int)), (1032, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2060, (1 : Int)), (1036, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2092, (1 : Int)), (1068, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1126, (-1 : Int)), (1134, (-1 : Int)), (1142, (-1 : Int)), (1158, (-1 : Int)), (1166, (-1 : Int)), (1190, (-1 : Int)), (1198, (-1 : Int)), (1206, (-1 : Int)), (1254, (-1 : Int)), (1262, (-1 : Int)), (1270, (-1 : Int)), (1286, (-1 : Int)), (1294, (-1 : Int)), (1318, (-1 : Int)), (1326, (-1 : Int)), (1334, (-1 : Int)), (1382, (-1 : Int)), (1390, (-1 : Int)), (1398, (-1 : Int)), (1414, (-1 : Int)), (1422, (-1 : Int)), (1446, (-1 : Int)), (1454, (-1 : Int)), (1462, (-1 : Int)), (1510, (-1 : Int)), (1518, (-1 : Int)), (1526, (-1 : Int)), (1542, (-1 : Int)), (1550, (-1 : Int)), (1574, (-1 : Int)), (1582, (-1 : Int)), (1590, (-1 : Int)), (1638, (-1 : Int)), (1646, (-1 : Int)), (1654, (-1 : Int)), (1670, (-1 : Int)), (1678, (-1 : Int)), (1702, (-1 : Int)), (1710, (-1 : Int)), (1718, (-1 : Int)), (1766, (-1 : Int)), (1774, (-1 : Int)), (1782, (-1 : Int)), (1798, (-1 : Int)), (1806, (-1 : Int)), (1830, (-1 : Int)), (1838, (-1 : Int)), (1846, (-1 : Int)), (1894, (-1 : Int)), (1902, (-1 : Int)), (1910, (-1 : Int)), (1926, (-1 : Int)), (1934, (-1 : Int)), (1958, (-1 : Int)), (1966, (-1 : Int)), (1974, (-1 : Int)), (2022, (-1 : Int)), (2030, (-1 : Int)), (2038, (-1 : Int)), (2054, (-1 : Int)), (2086, (-1 : Int))], none, some (-1 : Int)⟩,
    ⟨[(1132, (-1 : Int)), (1133, (-1 : Int)), (1134, (-1 : Int)), (1164, (-1 : Int)), (1165, (-1 : Int)), (1166, (-1 : Int)), (1196, (-1 : Int)), (1198, (-1 : Int)), (1260, (-1 : Int)), (1261, (-1 : Int)), (1262, (-1 : Int)), (1292, (-1 : Int)), (1293, (-1 : Int)), (1294, (-1 : Int)), (1324, (-1 : Int)), (1326, (-1 : Int)), (1388, (-1 : Int)), (1389, (-1 : Int)), (1390, (-1 : Int)), (1420, (-1 : Int)), (1421, (-1 : Int)), (1422, (-1 : Int)), (1452, (-1 : Int)), (1454, (-1 : Int)), (1516, (-1 : Int)), (1517, (-1 : Int)), (1518, (-1 : Int)), (1548, (-1 : Int)), (1549, (-1 : Int)), (1550, (-1 : Int)), (1580, (-1 : Int)), (1582, (-1 : Int)), (1644, (-1 : Int)), (1645, (-1 : Int)), (1646, (-1 : Int)), (1676, (-1 : Int)), (1677, (-1 : Int)), (1678, (-1 : Int)), (1708, (-1 : Int)), (1710, (-1 : Int)), (1772, (-1 : Int)), (1773, (-1 : Int)), (1774, (-1 : Int)), (1804, (-1 : Int)), (1805, (-1 : Int)), (1806, (-1 : Int)), (1836, (-1 : Int)), (1838, (-1 : Int)), (1900, (-1 : Int)), (1901, (-1 : Int)), (1902, (-1 : Int)), (1932, (-1 : Int)), (1933, (-1 : Int)), (1934, (-1 : Int)), (1964, (-1 : Int)), (1966, (-1 : Int)), (2028, (-1 : Int)), (2029, (-1 : Int)), (2030, (-1 : Int)), (2060, (-1 : Int)), (2092, (-1 : Int))], none, some (-1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R501J149t2_sparse19_part15_eq : erdos1011LP_n41_s10a5l7_R501J149t2_sparse19_part15 = erdos1011LPSelectRows (coverPreRows 10 7 501 2 (erdos1011CapUniverse 10 7 5) (erdos1011CandPairs 10 7) (erdos1011CoverCandidates 10 7 5 501)) [145, 146, 147, 149, 150, 153, 155, 156, 160, 162, 163] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R501J149t2_sparse19_part15_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R501J149t2_sparse19_part15, r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R501J149t2_sparse19_part15_eq] at hr
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l7_R501J149t2_sparse19_part12_sub
#print axioms erdos1011LP_n41_s10a5l7_R501J149t2_sparse19_part13_sub
#print axioms erdos1011LP_n41_s10a5l7_R501J149t2_sparse19_part14_sub
#print axioms erdos1011LP_n41_s10a5l7_R501J149t2_sparse19_part15_sub
end ProofLab.Erdos1011N41
