import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Sparse40
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_leaf80 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse40)
    (cert := [(0, true, 690), (1, true, 345), (2, true, 345), (3, true, 345), (4, true, 60), (5, true, 60), (6, true, 30), (7, true, 60), (8, true, 60), (9, true, 30), (10, true, 60), (11, true, 10), (12, true, 70), (13, true, 70), (14, true, 70), (15, true, 70), (16, true, 70), (17, true, 70), (18, true, 70), (19, true, 70), (20, true, 70), (21, true, 70), (22, true, 60), (23, true, 30), (24, true, 60), (25, true, 2070), (26, true, 345), (28, true, 132), (29, true, 903), (31, true, 2160), (32, true, 345), (33, true, 81), (34, true, 822), (35, true, 132), (36, true, 447), (37, true, 507), (38, true, 579), (39, true, 51), (42, true, 345), (43, true, 1350), (45, true, 315), (46, true, 1350), (47, true, 690), (49, true, 30), (51, true, 690), (52, true, 30), (53, true, 30), (54, true, 30), (55, true, 690), (57, true, 30), (58, true, 30), (59, true, 30), (60, true, 690), (62, true, 690), (64, true, 690), (66, true, 690), (67, true, 30), (68, true, 345), (69, true, 30), (70, true, 30), (71, true, 30), (72, true, 30), (73, true, 30), (74, true, 30), (75, true, 30), (76, true, 30), (77, true, 30), (78, true, 30), (79, true, 30), (80, true, 30), (81, true, 30), (82, true, 30), (86, false, 2070), (88, false, 2160), (90, false, 1350)])
    (bcert := [(1132, false, 30), (1133, false, 30), (1134, false, 30), (1164, false, 30), (1166, false, 30), (1196, false, 30), (1198, false, 30), (1260, false, 30), (1261, false, 30), (1388, false, 30), (1389, false, 30), (1516, false, 30), (1517, false, 30), (1636, false, 30), (1637, false, 30), (1638, false, 30), (1640, false, 30), (1641, false, 30), (1644, false, 30), (1645, false, 30), (1646, false, 30), (1652, false, 30), (1653, false, 30), (1656, false, 30), (1657, false, 30), (1668, false, 30), (1670, false, 30), (1676, false, 30), (1678, false, 30), (1700, false, 30), (1702, false, 30), (1708, false, 30), (1710, false, 30), (1764, false, 30), (1765, false, 30), (1768, false, 30), (1769, false, 30), (1772, false, 30), (1773, false, 30), (1780, false, 30), (1781, false, 30), (1784, false, 30), (1785, false, 30), (1892, false, 30), (1893, false, 30), (1896, false, 30), (1897, false, 30), (1900, false, 30), (1901, false, 30), (1908, false, 30), (1909, false, 30), (1912, false, 30), (1913, false, 30), (2020, false, 30), (2021, false, 30), (2024, false, 30), (2025, false, 30), (2028, false, 30), (2029, false, 30), (2036, false, 30), (2037, false, 30), (2040, false, 30)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse40_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_leaf81 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse40)
    (cert := [(0, true, 90), (1, true, 45), (2, true, 45), (3, true, 45), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 10), (19, true, 10), (20, true, 10), (21, true, 10), (25, true, 180), (26, true, 45), (27, true, 360), (28, true, 36), (29, true, 36), (30, true, 63), (32, true, 45), (33, true, 36), (34, true, 99), (36, true, 81), (37, true, 81), (40, true, 54), (41, true, 36), (42, true, 45), (44, true, 90), (45, true, 135), (48, true, 90), (50, true, 90), (56, true, 90), (61, true, 90), (62, true, 90), (63, true, 90), (65, true, 90), (68, true, 45), (86, false, 180), (87, false, 360), (90, true, 90), (91, false, 270)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse40_subset r hr

end ProofLab.Erdos1011N41
