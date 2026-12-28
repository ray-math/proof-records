import ProofLab.Erdos1011N41S10A5L5R253J101T4Sparse17

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t4_leaf34 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(1012, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(1012, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t4_sparse17)
    (cert := [(0, true, 10), (1, true, 10), (7, true, 5), (8, true, 5), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 5), (18, true, 2), (20, true, 5), (21, true, 5), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 6), (29, true, 6), (31, true, 5), (32, true, 10), (33, true, 50), (35, true, 5), (36, true, 5), (38, true, 10), (39, true, 10), (40, true, 10), (41, true, 2), (42, true, 2), (43, true, 2), (44, true, 2), (45, true, 2), (46, true, 12), (49, true, 5), (50, true, 2), (51, true, 5), (53, true, 5), (54, true, 10), (55, true, 5), (58, true, 10), (59, true, 5), (60, true, 2), (61, true, 2), (62, true, 2), (64, true, 12), (65, true, 2), (66, true, 2), (67, true, 2), (69, true, 12), (71, true, 2), (73, true, 6), (74, true, 6), (76, true, 8), (77, true, 2), (78, true, 2), (80, true, 12), (82, true, 5), (84, true, 10), (85, true, 5), (89, true, 2), (90, true, 3), (91, true, 5), (92, true, 5), (93, true, 10), (94, true, 8), (95, true, 5), (96, true, 10), (97, true, 10), (102, false, 50), (105, true, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t4_sparse17_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t4_leaf35 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(1012, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(1012, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t4_sparse17)
    (cert := [(2, true, 2), (3, true, 1), (4, true, 9), (5, true, 1), (6, true, 1), (7, true, 8), (9, true, 10), (10, true, 9), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (16, true, 2), (17, true, 10), (19, true, 10), (21, true, 6), (22, true, 4), (30, true, 8), (31, true, 10), (32, true, 10), (34, true, 10), (35, true, 10), (36, true, 6), (37, true, 4), (47, true, 8), (48, true, 52), (49, true, 10), (51, true, 10), (52, true, 8), (54, true, 12), (55, true, 10), (56, true, 2), (57, true, 8), (58, true, 12), (59, true, 2), (63, true, 8), (68, true, 6), (70, true, 2), (72, true, 4), (73, true, 4), (75, true, 8), (79, true, 2), (81, true, 6), (83, true, 10), (85, true, 20), (86, true, 10), (87, true, 3), (88, true, 2), (92, true, 10), (93, true, 10), (95, true, 10), (96, true, 9), (97, true, 10), (101, false, 10), (102, true, 10), (103, false, 52)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t4_sparse17_subset r hr


end ProofLab.Erdos1011N41
