import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse164

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf328 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse164)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 6), (5, true, 10), (8, true, 10), (9, true, 4), (10, true, 10), (13, true, 10), (14, true, 10), (17, true, 6), (19, true, 6), (20, true, 10), (21, true, 10), (24, true, 10), (25, true, 4), (26, true, 2), (27, true, 6), (28, true, 4), (29, true, 2), (30, true, 6), (31, true, 50), (33, true, 6), (34, true, 10), (35, true, 64), (37, true, 10), (38, true, 10), (40, true, 6), (41, true, 6), (42, true, 6), (43, true, 6), (44, true, 10), (45, true, 10), (46, true, 54), (49, true, 10), (51, true, 10), (52, true, 6), (53, true, 6), (54, true, 6), (55, true, 6), (58, true, 44), (59, true, 20), (60, true, 6), (61, true, 10), (62, true, 10), (63, true, 10), (65, true, 10), (66, true, 10), (67, true, 10), (68, true, 2), (69, true, 4), (70, true, 6), (71, true, 2), (72, true, 4), (73, true, 6), (74, true, 6), (75, true, 1), (76, true, 4), (77, true, 10), (78, true, 4), (79, true, 10), (80, true, 10), (81, true, 10), (82, true, 10), (85, false, 50), (87, true, 64), (90, true, 44), (92, true, 20), (93, false, 64)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse164_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf329 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse164)
    (cert := [(0, true, 10), (1, true, 10), (3, true, 64), (4, true, 6), (6, true, 4), (7, true, 10), (10, true, 10), (11, true, 10), (12, true, 74), (13, true, 6), (15, true, 4), (16, true, 10), (17, true, 6), (18, true, 6), (20, true, 10), (22, true, 10), (23, true, 4), (24, true, 6), (25, true, 4), (26, true, 2), (27, true, 6), (28, true, 4), (29, true, 2), (30, true, 6), (31, true, 124), (32, true, 14), (33, true, 6), (34, true, 10), (35, true, 88), (36, true, 10), (38, true, 6), (39, true, 4), (40, true, 6), (41, true, 6), (42, true, 6), (43, true, 6), (44, true, 10), (45, true, 10), (47, true, 44), (48, true, 10), (50, true, 64), (51, true, 10), (52, true, 6), (53, true, 6), (54, true, 6), (55, true, 6), (56, true, 4), (57, true, 10), (58, true, 74), (59, true, 20), (60, true, 6), (61, true, 20), (64, true, 10), (65, true, 20), (67, true, 10), (68, true, 2), (69, true, 4), (70, true, 6), (71, true, 2), (72, true, 4), (73, true, 6), (74, true, 6), (75, true, 1), (76, true, 4), (77, true, 10), (78, true, 10), (79, true, 4), (80, true, 10), (81, true, 10), (82, true, 10), (85, false, 124), (87, true, 88), (89, false, 14), (90, true, 88), (91, false, 64), (92, true, 20), (93, true, 34)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse164_subset r hr


end ProofLab.Erdos1011N41
