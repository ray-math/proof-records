import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Sparse35
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_leaf70 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR1013Rows ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR1013Rows ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R1013J405t2_sparse35)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 6), (4, true, 4), (5, true, 2), (6, true, 2), (9, true, 3), (10, true, 3), (11, true, 2), (12, true, 2), (13, true, 3), (14, true, 3), (25, true, 4), (26, true, 2), (27, true, 10), (28, true, 2), (29, true, 3), (30, true, 3), (32, true, 4), (33, true, 195), (36, true, 10), (40, true, 4), (41, true, 10), (42, true, 5), (43, true, 10), (44, true, 10), (45, true, 5), (46, true, 10), (47, true, 5), (48, true, 5), (49, true, 10), (50, true, 5), (51, true, 10), (52, true, 10), (53, true, 5), (54, true, 10), (55, true, 5), (56, true, 5), (57, true, 10), (58, true, 5), (59, true, 10), (60, true, 10), (61, true, 5), (62, true, 10), (63, true, 5), (64, true, 10), (65, true, 2), (66, true, 10), (67, true, 10), (68, true, 10), (69, true, 10), (70, true, 10), (71, true, 10), (72, true, 10), (73, true, 6), (74, true, 5), (75, true, 5), (76, true, 5), (77, true, 5), (78, true, 5), (79, true, 5), (80, true, 5), (81, true, 5), (82, true, 5), (83, true, 5), (84, true, 5), (85, true, 5), (86, true, 5), (87, true, 5), (91, false, 10), (92, false, 195)])
    (bcert := [(1126, false, 5), (1132, false, 5), (1133, false, 5), (1134, false, 5), (1142, false, 5), (1158, false, 5), (1164, false, 5), (1166, false, 5), (1190, false, 5), (1196, false, 5), (1198, false, 5), (1254, false, 5), (1260, false, 5), (1261, false, 5), (1262, false, 5), (1270, false, 5), (1382, false, 5), (1388, false, 5), (1389, false, 5), (1390, false, 5), (1398, false, 5), (1510, false, 5), (1516, false, 5), (1517, false, 5), (1518, false, 5), (1526, false, 5), (1638, false, 5), (1644, false, 5), (1646, false, 5), (1670, false, 5), (1676, false, 5), (1678, false, 5), (1702, false, 5), (1708, false, 5), (1710, false, 5)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R1013J405t2_sparse35_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_leaf71 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR1013Rows ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR1013Rows ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R1013J405t2_sparse35)
    (cert := [(4, true, 36), (5, true, 18), (6, true, 18), (7, true, 45), (8, true, 45), (9, true, 27), (10, true, 27), (11, true, 18), (12, true, 18), (13, true, 54), (15, true, 4), (16, true, 4), (17, true, 4), (18, true, 4), (19, true, 4), (20, true, 4), (21, true, 4), (22, true, 4), (23, true, 4), (24, true, 4), (25, true, 4), (26, true, 18), (28, true, 18), (29, true, 54), (31, true, 36), (34, true, 108), (35, true, 108), (37, true, 18), (38, true, 18), (39, true, 36), (65, true, 18), (92, true, 108), (93, false, 108)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R1013J405t2_sparse35_subset r hr

end ProofLab.Erdos1011N41
