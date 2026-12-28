import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse26

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf52 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1134, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1132, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1134, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1132, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse26)
    (cert := [(0, true, 1), (1, true, 1), (2, true, 1), (4, true, 1), (5, true, 1), (8, true, 1), (9, true, 1), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (17, true, 2), (18, true, 1), (20, true, 1), (21, true, 2), (23, true, 1), (24, true, 1), (25, true, 1), (26, true, 1), (27, true, 2), (30, true, 3), (31, true, 1), (33, true, 35), (34, true, 11), (35, true, 1), (36, true, 1), (37, true, 2), (38, true, 1), (40, true, 1), (41, true, 1), (43, true, 1), (44, true, 11), (45, true, 2), (46, true, 2), (48, true, 2), (49, true, 2), (50, true, 4), (52, true, 1), (53, true, 10), (57, true, 2), (59, true, 2), (62, true, 3), (63, true, 2), (64, true, 2), (66, true, 4), (67, true, 1), (70, true, 3), (72, true, 1), (75, true, 3), (76, true, 2), (77, true, 2), (78, true, 4), (80, true, 2), (81, true, 4), (82, true, 2), (83, true, 4), (84, true, 4), (85, true, 1), (87, true, 1), (90, true, 1), (93, true, 1), (94, true, 1), (95, false, 35), (99, true, 11), (100, true, 1), (105, false, 11), (106, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse26_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf53 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1134, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1132, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1134, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1132, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse26)
    (cert := [(0, true, 4), (1, true, 4), (3, true, 4), (5, true, 4), (6, true, 4), (7, true, 4), (8, true, 4), (9, true, 4), (10, true, 4), (11, true, 4), (13, true, 2), (15, true, 2), (16, true, 2), (19, true, 2), (20, true, 2), (22, true, 2), (23, true, 2), (26, true, 2), (28, true, 2), (29, true, 2), (31, true, 4), (32, true, 4), (33, true, 38), (35, true, 2), (36, true, 4), (37, true, 2), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 8), (42, true, 4), (43, true, 2), (44, true, 8), (45, true, 2), (47, true, 2), (48, true, 2), (49, true, 2), (50, true, 6), (51, true, 2), (54, true, 8), (55, true, 4), (56, true, 4), (57, true, 2), (58, true, 2), (60, true, 2), (61, true, 4), (63, true, 2), (65, true, 2), (66, true, 6), (67, true, 2), (68, true, 4), (69, true, 2), (71, true, 2), (73, true, 2), (74, true, 4), (76, true, 2), (77, true, 2), (78, true, 6), (79, true, 2), (81, true, 6), (82, true, 2), (83, true, 6), (84, true, 6), (85, true, 1), (86, true, 1), (87, true, 4), (88, true, 2), (89, true, 8), (90, true, 4), (91, true, 4), (92, false, 4), (93, true, 4), (94, true, 8), (95, false, 38), (96, false, 4), (100, true, 4), (105, false, 8), (106, true, 16)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse26_subset r hr


end ProofLab.Erdos1011N41
