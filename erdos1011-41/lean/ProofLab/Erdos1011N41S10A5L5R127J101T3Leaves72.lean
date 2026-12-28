import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse72

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf144 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse72)
    (cert := [(1, true, 228), (3, true, 228), (5, true, 228), (6, true, 228), (8, true, 228), (9, true, 228), (10, true, 228), (11, true, 228), (12, true, 228), (13, true, 180), (14, true, 190), (22, true, 48), (27, true, 12), (28, true, 36), (29, true, 228), (30, true, 190), (33, true, 228), (34, true, 38), (35, true, 152), (36, true, 228), (37, true, 114), (38, true, 76), (43, true, 48), (46, true, 24), (47, true, 24), (50, true, 48), (51, true, 48), (59, true, 48), (60, true, 4588), (62, true, 418), (64, true, 418), (66, true, 418), (69, true, 48), (73, true, 48), (75, true, 48), (76, true, 48), (77, true, 38), (78, true, 228), (79, true, 152), (81, true, 190), (82, true, 228), (83, true, 114), (84, true, 228), (85, true, 76), (88, true, 48), (92, true, 48), (94, true, 48), (96, true, 48), (101, true, 836), (103, true, 48), (107, true, 836), (109, true, 418), (111, true, 836), (112, true, 418), (114, true, 48), (116, true, 12), (117, true, 36), (119, true, 48), (120, true, 48), (122, true, 48), (125, true, 48), (126, true, 161), (128, true, 228), (129, true, 228), (131, true, 228), (132, true, 228), (135, true, 228), (136, true, 228), (137, false, 190), (142, false, 4588)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse72_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf145 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse72)
    (cert := [(0, true, 58), (2, true, 80), (4, true, 80), (7, true, 80), (9, true, 80), (11, true, 80), (12, true, 80), (14, true, 10), (15, true, 22), (16, true, 22), (17, true, 22), (18, true, 22), (19, true, 22), (20, true, 14), (21, true, 18), (22, true, 80), (23, true, 22), (24, true, 22), (25, true, 22), (26, true, 22), (28, true, 112), (30, true, 70), (31, true, 20), (32, true, 22), (33, true, 80), (34, true, 10), (36, true, 90), (39, true, 22), (40, true, 22), (41, true, 14), (42, true, 18), (43, true, 80), (44, true, 22), (45, true, 22), (48, true, 112), (49, true, 22), (50, true, 112), (52, true, 112), (53, true, 138), (54, true, 260), (55, true, 22), (56, true, 22), (57, true, 22), (58, true, 22), (59, true, 112), (61, true, 80), (62, true, 10), (63, true, 22), (64, true, 90), (65, true, 190), (67, true, 22), (68, true, 22), (69, true, 112), (70, true, 22), (71, true, 22), (72, true, 98), (73, true, 14), (74, true, 22), (75, true, 112), (76, true, 112), (77, true, 10), (79, true, 80), (80, true, 22), (81, true, 10), (82, true, 80), (83, true, 80), (84, true, 10), (86, true, 22), (87, true, 22), (89, true, 112), (90, true, 22), (91, true, 22), (92, true, 112), (93, true, 22), (95, true, 112), (97, true, 112), (98, true, 22), (99, true, 80), (100, true, 60), (101, true, 40), (102, true, 22), (104, true, 14), (105, true, 98), (106, true, 60), (107, true, 120), (108, true, 80), (109, true, 10), (110, true, 180), (112, true, 90), (113, true, 22), (115, true, 112), (117, true, 112), (118, true, 22), (119, true, 112), (121, true, 112), (122, true, 112), (123, true, 22), (124, true, 23), (127, true, 80), (130, true, 80), (131, true, 80), (133, false, 1126), (135, true, 80), (136, true, 80), (137, false, 10), (138, false, 1036), (140, false, 138), (141, true, 260), (143, false, 280)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse72_subset r hr


end ProofLab.Erdos1011N41
