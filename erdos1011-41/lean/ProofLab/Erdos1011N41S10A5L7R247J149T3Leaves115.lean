import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse115

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf230 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1198, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1134, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1132, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1390, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1198, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1134, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1132, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1390, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse115)
    (cert := [(0, true, 18), (3, true, 16), (4, true, 2), (5, true, 18), (6, true, 18), (8, true, 18), (9, true, 18), (10, true, 18), (11, true, 18), (12, true, 8), (13, true, 18), (14, true, 18), (15, true, 2), (17, true, 9), (18, true, 2), (20, true, 9), (22, true, 9), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 4), (28, true, 16), (29, true, 16), (30, true, 9), (31, true, 18), (32, true, 2), (33, true, 9), (34, true, 18), (35, true, 9), (36, true, 9), (38, true, 9), (39, true, 74), (41, true, 2), (42, true, 2), (43, true, 2), (44, true, 2), (46, true, 20), (47, true, 18), (48, true, 18), (49, true, 9), (51, true, 2), (52, true, 2), (53, true, 18), (55, true, 9), (56, true, 2), (57, true, 2), (58, true, 4), (59, true, 16), (60, true, 9), (62, true, 18), (64, true, 9), (66, true, 9), (68, true, 18), (70, true, 9), (72, true, 2), (73, true, 2), (75, true, 20), (76, true, 2), (77, true, 14), (78, true, 6), (79, true, 2), (81, true, 20), (83, true, 20), (84, true, 1), (85, true, 8), (87, true, 18), (88, true, 10), (89, true, 16), (90, true, 36), (102, true, 36), (105, true, 18), (106, true, 16), (108, false, 74)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse115_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf231 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1198, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1134, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1132, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1390, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1198, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1134, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1132, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1390, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse115)
    (cert := [(1, true, 2), (2, true, 2), (6, true, 2), (7, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (13, true, 2), (14, true, 2), (16, true, 1), (19, true, 1), (21, true, 1), (27, true, 2), (29, true, 4), (30, true, 1), (31, true, 2), (33, true, 1), (34, true, 2), (35, true, 1), (37, true, 1), (40, true, 2), (45, true, 2), (47, true, 2), (48, true, 2), (49, true, 1), (50, true, 4), (53, true, 1), (54, true, 2), (58, true, 2), (61, true, 1), (63, true, 2), (65, true, 1), (66, true, 2), (67, true, 4), (69, true, 1), (71, true, 2), (74, true, 2), (78, true, 2), (80, true, 2), (82, true, 2), (85, true, 1), (86, true, 2), (87, true, 2), (88, true, 2), (89, true, 2), (90, true, 3), (96, true, 5), (102, true, 4), (105, true, 2), (106, true, 4), (108, true, 2), (109, false, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse115_subset r hr


end ProofLab.Erdos1011N41
