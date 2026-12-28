import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse215

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf430 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse215)
    (cert := [(0, true, 14), (2, true, 14), (3, true, 14), (4, true, 14), (6, true, 14), (7, true, 14), (8, true, 14), (9, true, 14), (10, true, 14), (11, true, 12), (13, true, 14), (17, true, 2), (19, true, 2), (22, true, 14), (25, true, 14), (28, true, 14), (31, true, 2), (34, true, 2), (37, true, 2), (39, true, 2), (40, true, 14), (41, true, 14), (43, true, 2), (46, true, 14), (49, true, 14), (51, true, 14), (52, true, 14), (53, true, 204), (54, true, 14), (55, true, 14), (57, true, 2), (59, true, 2), (61, true, 2), (64, true, 2), (66, true, 204), (67, true, 14), (69, true, 14), (71, true, 14), (74, true, 2), (76, true, 2), (78, true, 2), (80, true, 2), (81, true, 190), (82, true, 28), (86, true, 2), (87, true, 28), (89, true, 14), (91, true, 28), (93, true, 14), (96, true, 2), (98, true, 2), (100, true, 2), (102, true, 2), (104, true, 2), (105, true, 2), (106, true, 5), (108, true, 14), (109, true, 14), (111, true, 14), (112, true, 14), (113, true, 14), (115, true, 14), (118, true, 232), (119, false, 190), (121, true, 14), (122, true, 204)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse215_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf431 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse215)
    (cert := [(1, true, 228), (2, true, 228), (4, true, 228), (5, true, 228), (7, true, 228), (9, true, 228), (10, true, 228), (12, true, 168), (14, true, 216), (15, true, 190), (16, true, 72), (18, true, 12), (19, true, 60), (20, true, 114), (21, true, 228), (22, true, 76), (23, true, 190), (24, true, 228), (26, true, 38), (27, true, 228), (28, true, 152), (29, true, 48), (30, true, 24), (32, true, 60), (33, true, 12), (35, true, 60), (36, true, 12), (38, true, 72), (40, true, 228), (41, true, 228), (42, true, 228), (43, true, 60), (44, true, 12), (45, true, 114), (46, true, 228), (47, true, 76), (48, true, 38), (49, true, 228), (50, true, 152), (54, true, 190), (55, true, 228), (56, true, 72), (58, true, 72), (60, true, 72), (62, true, 60), (63, true, 12), (65, true, 4754), (68, true, 418), (70, true, 418), (72, true, 418), (73, true, 72), (75, true, 72), (77, true, 72), (79, true, 72), (83, true, 836), (84, true, 24), (85, true, 48), (88, true, 836), (90, true, 418), (92, true, 836), (94, true, 418), (95, true, 72), (97, true, 72), (99, true, 72), (101, true, 72), (103, true, 72), (105, true, 72), (106, true, 137), (107, true, 228), (110, true, 228), (111, true, 228), (112, true, 228), (113, true, 228), (115, true, 228), (120, true, 228), (121, false, 4754)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse215_subset r hr


end ProofLab.Erdos1011N41
