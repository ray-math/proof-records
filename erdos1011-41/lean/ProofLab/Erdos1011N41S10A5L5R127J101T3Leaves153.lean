import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse153

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf306 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse153)
    (cert := [(1, true, 14), (2, true, 2), (3, true, 14), (4, true, 12), (5, true, 14), (6, true, 14), (7, true, 14), (8, true, 14), (10, true, 8), (11, true, 8), (13, true, 8), (14, true, 8), (16, true, 4), (17, true, 4), (18, true, 8), (19, true, 6), (20, true, 2), (22, true, 8), (23, true, 8), (26, true, 14), (28, true, 14), (30, true, 8), (31, true, 14), (32, true, 14), (33, true, 14), (34, true, 8), (35, true, 2), (36, true, 6), (37, true, 8), (39, true, 8), (40, true, 6), (41, true, 2), (42, true, 8), (43, true, 8), (44, true, 6), (45, true, 2), (47, true, 8), (48, true, 8), (50, true, 8), (52, true, 8), (54, true, 8), (56, true, 8), (59, true, 6), (60, true, 10), (61, true, 6), (63, true, 8), (64, true, 4), (65, true, 14), (67, true, 4), (71, true, 2), (72, true, 6), (73, true, 10), (74, true, 6), (75, true, 2), (76, true, 8), (78, true, 8), (79, true, 8), (80, true, 4), (81, true, 4), (82, true, 8), (84, true, 1), (85, true, 1), (86, true, 5), (87, true, 14), (88, true, 14), (89, true, 14), (90, true, 14), (91, true, 14), (92, true, 14), (95, false, 72), (96, true, 14), (97, false, 26), (99, true, 42), (100, true, 14), (101, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse153_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf307 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse153)
    (cert := [(0, true, 3), (1, true, 3), (3, true, 3), (6, true, 3), (7, true, 3), (8, true, 3), (9, true, 3), (10, true, 6), (11, true, 3), (12, true, 3), (13, true, 6), (14, true, 6), (15, true, 3), (16, true, 3), (18, true, 6), (21, true, 6), (22, true, 6), (24, true, 6), (25, true, 21), (27, true, 21), (29, true, 6), (34, true, 6), (35, true, 1), (36, true, 5), (38, true, 6), (39, true, 6), (41, true, 6), (42, true, 6), (43, true, 6), (44, true, 1), (45, true, 5), (46, true, 4), (47, true, 2), (48, true, 6), (49, true, 6), (51, true, 6), (53, true, 6), (55, true, 3), (57, true, 3), (58, true, 4), (59, true, 1), (60, true, 7), (62, true, 3), (63, true, 3), (65, true, 3), (66, true, 7), (67, true, 2), (68, true, 4), (69, true, 7), (70, true, 3), (74, true, 12), (75, true, 6), (76, true, 6), (77, true, 6), (79, true, 6), (81, true, 6), (82, true, 6), (83, true, 3), (88, true, 3), (89, true, 3), (90, true, 3), (91, true, 3), (92, true, 3), (93, false, 3), (95, false, 51), (96, true, 3), (97, true, 3), (98, false, 27), (100, false, 21), (101, false, 21)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse153_subset r hr


end ProofLab.Erdos1011N41
