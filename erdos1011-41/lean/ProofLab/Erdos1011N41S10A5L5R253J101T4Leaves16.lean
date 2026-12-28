import ProofLab.Erdos1011N41S10A5L5R253J101T4Sparse16

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t4_leaf32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(1012, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(1012, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t4_sparse16)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 1), (5, true, 1), (6, true, 2), (8, true, 1), (9, true, 1), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 1), (18, true, 1), (19, true, 1), (21, true, 1), (22, true, 2), (25, true, 1), (26, true, 1), (28, true, 2), (29, true, 12), (30, true, 1), (31, true, 2), (32, true, 1), (33, true, 2), (35, true, 1), (36, true, 11), (38, true, 1), (40, true, 1), (42, true, 1), (43, true, 1), (45, true, 3), (46, true, 1), (47, true, 1), (48, true, 1), (50, true, 1), (51, true, 1), (52, true, 1), (53, true, 1), (54, true, 2), (55, true, 1), (56, true, 1), (57, true, 1), (58, true, 1), (59, true, 3), (61, true, 1), (63, true, 1), (65, true, 1), (66, true, 3), (68, true, 1), (71, true, 3), (73, true, 2), (74, true, 1), (75, true, 3), (76, true, 1), (77, true, 1), (78, true, 1), (79, true, 1), (80, true, 1), (82, true, 2), (83, true, 2), (85, true, 1), (86, true, 1), (87, true, 2), (88, true, 2), (93, false, 12), (94, true, 2), (95, true, 2), (97, false, 11)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t4_sparse16_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t4_leaf33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(1012, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(1012, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t4_sparse16)
    (cert := [(0, true, 18), (1, true, 18), (2, true, 18), (3, true, 18), (4, true, 9), (5, true, 9), (6, true, 18), (7, true, 2), (8, true, 9), (9, true, 9), (10, true, 9), (11, true, 9), (12, true, 9), (13, true, 4), (14, true, 9), (15, true, 9), (16, true, 4), (17, true, 4), (18, true, 4), (19, true, 4), (20, true, 4), (22, true, 14), (23, true, 6), (24, true, 2), (26, true, 7), (27, true, 2), (28, true, 14), (29, true, 96), (30, true, 9), (31, true, 18), (32, true, 9), (33, true, 20), (34, true, 2), (35, true, 4), (37, true, 18), (38, true, 4), (39, true, 4), (41, true, 4), (43, true, 4), (44, true, 22), (46, true, 9), (47, true, 4), (48, true, 7), (49, true, 2), (50, true, 11), (51, true, 9), (52, true, 7), (53, true, 9), (54, true, 18), (55, true, 9), (56, true, 4), (57, true, 4), (58, true, 4), (59, true, 22), (60, true, 4), (62, true, 4), (64, true, 4), (66, true, 22), (67, true, 4), (69, true, 4), (70, true, 18), (72, true, 12), (73, true, 10), (75, true, 22), (76, true, 9), (77, true, 11), (78, true, 7), (79, true, 9), (80, true, 4), (81, true, 5), (82, true, 18), (83, true, 18), (84, true, 5), (85, true, 9), (86, true, 9), (87, true, 18), (88, true, 14), (93, false, 96), (94, true, 20), (95, true, 18), (96, false, 2), (97, true, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t4_sparse16_subset r hr


end ProofLab.Erdos1011N41
