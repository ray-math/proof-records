import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Sparse49
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_leaf98 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse49)
    (cert := [(1, true, 2), (2, true, 2), (3, true, 1), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 1), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 1), (16, true, 1), (17, true, 1), (22, true, 2), (23, true, 2), (24, true, 2), (26, true, 1), (27, true, 2), (28, true, 3), (29, true, 3), (30, true, 2), (31, true, 1), (32, true, 2), (33, true, 1), (34, true, 1), (35, true, 1), (36, true, 1), (37, true, 2), (39, true, 8), (40, true, 7), (43, true, 2), (50, true, 2), (53, true, 1), (54, true, 2), (55, true, 2), (56, true, 2), (58, true, 2), (59, true, 2), (61, true, 2), (74, true, 6), (78, true, 3), (79, true, 2), (80, true, 2), (82, true, 10), (83, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse49_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_leaf99 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(518, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(518, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse49)
    (cert := [(0, true, 2), (3, true, 1), (6, true, 2), (8, true, 1), (12, true, 2), (13, true, 7), (14, true, 6), (18, true, 2), (19, true, 1), (20, true, 2), (21, true, 1), (25, true, 1), (28, true, 2), (31, true, 1), (37, true, 2), (38, true, 14), (41, true, 1), (42, true, 1), (44, true, 7), (45, true, 1), (46, true, 1), (47, true, 6), (48, true, 1), (49, true, 1), (51, true, 1), (52, true, 1), (54, true, 2), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 2), (60, true, 2), (62, true, 1), (63, true, 1), (64, true, 1), (65, true, 1), (66, true, 1), (67, true, 1), (68, true, 1), (69, true, 1), (70, true, 1), (71, true, 1), (72, true, 1), (73, true, 1), (75, true, 1), (78, true, 2), (82, true, 16), (83, true, 2), (84, false, 2), (85, false, 7), (86, false, 6)])
    (bcert := [(1132, false, 1), (1133, false, 1), (1134, false, 1), (1164, false, 1), (1166, false, 1), (1196, false, 1), (1198, false, 1), (1260, false, 1), (1261, false, 1), (1388, false, 1), (1389, false, 1), (1516, false, 1), (1517, false, 1), (1636, false, 1), (1637, false, 1), (1638, false, 1), (1640, false, 1), (1641, false, 1), (1644, false, 1), (1645, false, 1), (1646, false, 1), (1652, false, 1), (1653, false, 1), (1656, false, 1), (1657, false, 1), (1668, false, 1), (1670, false, 1), (1676, false, 1), (1678, false, 1), (1700, false, 1), (1702, false, 1), (1708, false, 1), (1710, false, 1), (1764, false, 1), (1765, false, 1), (1768, false, 1), (1769, false, 1), (1772, false, 1), (1773, false, 1), (1780, false, 1), (1781, false, 1), (1784, false, 1), (1785, false, 1), (1892, false, 1), (1893, false, 1), (1896, false, 1), (1897, false, 1), (1900, false, 1), (1901, false, 1), (1908, false, 1), (1909, false, 1), (1912, false, 1), (1913, false, 1), (2020, false, 1), (2021, false, 1), (2024, false, 1), (2025, false, 1), (2028, false, 1), (2029, false, 1), (2036, false, 1), (2037, false, 1), (2040, false, 1), (2041, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse49_subset r hr

end ProofLab.Erdos1011N41
