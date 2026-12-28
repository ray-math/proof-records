import ProofLab.Erdos1011N41S10A5L7R247J149T4Sparse14

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t4_leaf28 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t4_sparse14)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 1), (4, true, 2), (5, true, 1), (6, true, 2), (7, true, 1), (8, true, 1), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 1), (18, true, 1), (20, true, 1), (22, true, 1), (23, true, 1), (24, true, 2), (25, true, 2), (26, true, 4), (28, true, 1), (29, true, 2), (30, true, 1), (32, true, 2), (33, true, 1), (34, true, 1), (35, true, 19), (38, true, 1), (39, true, 1), (41, true, 1), (43, true, 1), (45, true, 3), (46, true, 1), (47, true, 1), (48, true, 1), (49, true, 1), (50, true, 1), (51, true, 1), (52, true, 1), (53, true, 1), (54, true, 3), (56, true, 1), (57, true, 1), (58, true, 2), (59, true, 1), (60, true, 1), (61, true, 2), (63, true, 1), (65, true, 1), (67, true, 3), (69, true, 1), (71, true, 1), (72, true, 2), (74, true, 1), (78, true, 3), (80, true, 3), (81, true, 1), (83, true, 2), (84, true, 2), (85, true, 1), (93, true, 2), (94, true, 2), (95, false, 4), (96, true, 2), (97, false, 19)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t4_sparse14_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t4_leaf29 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t4_sparse14)
    (cert := [(0, true, 18), (1, true, 18), (2, true, 18), (3, true, 4), (4, true, 18), (5, true, 14), (6, true, 18), (7, true, 14), (8, true, 4), (9, true, 18), (10, true, 18), (11, true, 18), (12, true, 4), (13, true, 9), (14, true, 4), (15, true, 9), (16, true, 9), (17, true, 4), (18, true, 4), (19, true, 4), (21, true, 4), (23, true, 10), (24, true, 12), (25, true, 16), (26, true, 94), (27, true, 2), (28, true, 9), (29, true, 18), (30, true, 4), (31, true, 2), (32, true, 18), (33, true, 9), (34, true, 9), (36, true, 18), (37, true, 4), (39, true, 4), (40, true, 4), (42, true, 4), (44, true, 22), (46, true, 9), (47, true, 4), (48, true, 4), (49, true, 7), (50, true, 9), (51, true, 11), (52, true, 4), (53, true, 4), (54, true, 22), (55, true, 2), (56, true, 7), (57, true, 11), (58, true, 16), (59, true, 9), (60, true, 9), (61, true, 18), (62, true, 4), (64, true, 4), (66, true, 22), (68, true, 4), (70, true, 12), (71, true, 10), (73, true, 4), (75, true, 6), (76, true, 6), (77, true, 10), (79, true, 22), (81, true, 4), (82, true, 5), (83, true, 18), (84, true, 18), (85, true, 14), (92, false, 2), (93, true, 20), (94, true, 16), (95, false, 94), (96, true, 18), (97, true, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t4_sparse14_subset r hr


end ProofLab.Erdos1011N41
