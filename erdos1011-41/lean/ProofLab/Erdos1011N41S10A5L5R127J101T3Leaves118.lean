import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse118

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf236 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse118)
    (cert := [(0, true, 38), (1, true, 34), (2, true, 38), (3, true, 38), (4, true, 38), (5, true, 4), (6, true, 38), (7, true, 38), (8, true, 4), (9, true, 4), (10, true, 4), (11, true, 4), (12, true, 4), (13, true, 6), (14, true, 36), (15, true, 4), (16, true, 4), (17, true, 4), (18, true, 4), (19, true, 42), (20, true, 19), (21, true, 4), (22, true, 19), (23, true, 19), (24, true, 4), (25, true, 4), (27, true, 20), (28, true, 22), (29, true, 4), (30, true, 4), (31, true, 42), (32, true, 4), (33, true, 42), (34, true, 42), (35, true, 38), (36, true, 38), (37, true, 292), (39, true, 4), (40, true, 4), (41, true, 4), (42, true, 4), (43, true, 42), (45, true, 19), (46, true, 4), (47, true, 19), (48, true, 19), (49, true, 4), (50, true, 4), (52, true, 42), (53, true, 4), (54, true, 4), (55, true, 14), (56, true, 2), (57, true, 26), (58, true, 4), (59, true, 42), (63, true, 42), (65, true, 19), (66, true, 4), (67, true, 19), (68, true, 19), (69, true, 4), (70, true, 4), (72, true, 42), (73, true, 4), (74, true, 4), (75, true, 42), (76, true, 4), (77, true, 42), (78, true, 42), (79, true, 4), (80, true, 19), (81, true, 19), (82, true, 19), (83, true, 4), (84, true, 38), (85, true, 4), (86, true, 19), (87, true, 19), (88, true, 19), (89, true, 38), (90, true, 19), (91, true, 4), (94, true, 42), (96, true, 42), (97, true, 4), (98, true, 42), (99, true, 42), (100, true, 42), (101, true, 4), (102, true, 15), (104, true, 38), (105, true, 34), (106, true, 38), (107, true, 38), (108, false, 422), (109, true, 38), (110, true, 38), (112, true, 38), (114, true, 38), (115, true, 38), (116, true, 38), (118, true, 38), (119, true, 38), (120, false, 292)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse118_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf237 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse118)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (6, true, 22), (7, true, 22), (14, true, 12), (19, true, 12), (20, true, 11), (22, true, 11), (23, true, 11), (26, true, 2), (28, true, 10), (31, true, 12), (33, true, 12), (34, true, 12), (35, true, 22), (36, true, 22), (38, true, 22), (44, true, 12), (45, true, 11), (47, true, 11), (48, true, 11), (51, true, 12), (55, true, 6), (56, true, 6), (60, true, 2), (61, true, 10), (62, true, 10), (64, true, 2), (65, true, 11), (67, true, 11), (68, true, 11), (71, true, 12), (75, true, 12), (77, true, 12), (78, true, 12), (80, true, 11), (81, true, 11), (82, true, 11), (84, true, 12), (86, true, 11), (87, true, 11), (88, true, 11), (89, true, 22), (90, true, 11), (92, true, 2), (93, true, 10), (95, true, 12), (98, true, 12), (99, true, 12), (100, true, 12), (102, true, 1), (103, true, 10), (104, true, 22), (105, true, 22), (106, true, 22), (107, true, 22), (108, false, 98), (109, true, 22), (110, true, 22), (112, true, 22), (114, true, 22), (115, true, 22), (116, true, 22), (118, true, 22), (119, true, 22), (120, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse118_subset r hr


end ProofLab.Erdos1011N41
