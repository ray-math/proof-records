import ProofLab.Erdos1011N41S10A5L9R477J85T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R477J85t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 2 ++ [⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(398, (1 : Int))], some (1 : Int), none⟩, ⟨[(424, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 2 ++ [⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(398, (1 : Int))], some (1 : Int), none⟩, ⟨[(424, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R477J85t2_sparse0)
    (cert := [(0, true, 839), (1, true, 169), (2, true, 24), (3, true, 43), (4, true, 692), (5, true, 545), (6, true, 58), (7, true, 264), (8, true, 692), (9, true, 2382), (10, true, 398), (11, true, 398), (12, true, 49), (13, true, 2627), (15, true, 300), (16, true, 741), (17, true, 294), (18, true, 251), (19, true, 839), (20, true, 5291), (21, true, 398), (22, true, 245), (23, true, 229), (24, true, 61), (25, true, 37), (26, true, 147), (27, true, 147), (28, true, 147), (29, true, 398), (30, true, 343), (31, true, 1886), (32, true, 4648), (33, true, 98), (35, true, 398), (36, true, 229), (37, true, 229), (38, true, 392), (39, true, 6), (40, true, 55), (41, true, 741), (42, true, 120), (43, true, 109), (44, true, 49), (45, true, 229), (46, true, 202), (47, true, 76), (48, true, 169), (49, true, 60), (50, true, 398), (51, true, 229), (52, true, 6), (53, true, 392), (54, true, 398), (55, true, 12), (56, true, 784), (57, true, 398), (58, true, 398), (59, true, 147), (60, true, 98), (61, true, 147), (62, true, 398), (63, true, 796), (64, true, 343), (65, true, 398), (66, true, 147), (67, true, 98), (68, true, 147), (69, true, 30), (70, true, 169), (71, true, 692), (72, true, 365), (73, true, 5242), (74, true, 398), (75, true, 245), (76, true, 343), (77, true, 49), (78, true, 49), (79, true, 147), (80, true, 98), (81, true, 147), (82, true, 343), (83, true, 147), (84, true, 98), (85, true, 147), (86, true, 98), (87, true, 147), (88, true, 98), (89, true, 49), (90, true, 147), (91, true, 49), (92, true, 98), (93, false, 398), (94, false, 1886), (96, false, 4648)])
    (bcert := [(1126, false, 147), (1134, false, 147), (1142, false, 147), (1156, false, 98), (1157, false, 98), (1160, false, 98), (1161, false, 98), (1164, false, 98), (1190, false, 147), (1206, false, 49), (1254, false, 147), (1262, false, 147), (1284, false, 98), (1285, false, 98), (1288, false, 98), (1289, false, 98), (1292, false, 98), (1382, false, 147), (1390, false, 147), (1412, false, 98), (1420, false, 98), (1446, false, 98), (1636, false, 245), (1637, false, 245), (1638, false, 147), (1640, false, 245), (1641, false, 245), (1644, false, 245), (1645, false, 196), (1646, false, 147), (1652, false, 245), (1653, false, 98), (1654, false, 49), (1656, false, 98), (1657, false, 98), (1668, false, 98), (1669, false, 49), (1672, false, 49), (1673, false, 49), (1676, false, 98), (1700, false, 245), (1702, false, 49), (1708, false, 196), (1716, false, 147), (1764, false, 245), (1765, false, 196), (1766, false, 147), (1768, false, 196), (1769, false, 196), (1772, false, 245), (1773, false, 147), (1774, false, 147), (1780, false, 196), (1781, false, 49), (1784, false, 49), (1785, false, 49), (1796, false, 98), (1797, false, 49), (1800, false, 49), (1801, false, 49), (1804, false, 98), (1892, false, 245), (1894, false, 147), (1900, false, 245), (1902, false, 147), (1924, false, 98), (1932, false, 98), (1956, false, 98), (1964, false, 98)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R477J85t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R477J85t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 2 ++ [⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(398, (1 : Int))], some (1 : Int), none⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 2 ++ [⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(398, (1 : Int))], some (1 : Int), none⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R477J85t2_sparse0)
    (cert := [(13, true, 1), (14, true, 1), (16, true, 2), (17, true, 1), (20, true, 2), (31, true, 1), (34, true, 2), (94, false, 1), (97, false, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R477J85t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
