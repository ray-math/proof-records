import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse91

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf182 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse91)
    (cert := [(0, true, 42), (1, true, 42), (2, true, 42), (3, true, 42), (4, true, 42), (5, true, 42), (6, true, 42), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 4), (13, true, 40), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 44), (19, true, 21), (20, true, 2), (21, true, 21), (22, true, 21), (23, true, 2), (24, true, 2), (25, true, 8), (26, true, 36), (27, true, 2), (28, true, 2), (29, true, 44), (30, true, 2), (31, true, 44), (32, true, 44), (33, true, 42), (34, true, 40), (35, true, 236), (37, true, 42), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 44), (44, true, 19), (45, true, 2), (46, true, 2), (47, true, 21), (48, true, 21), (49, true, 2), (50, true, 2), (52, true, 44), (53, true, 2), (54, true, 2), (56, true, 44), (57, true, 2), (58, true, 6), (60, true, 38), (62, true, 44), (64, true, 21), (65, true, 2), (66, true, 21), (67, true, 21), (68, true, 2), (69, true, 2), (72, true, 44), (73, true, 2), (74, true, 2), (75, true, 44), (76, true, 2), (77, true, 44), (78, true, 44), (79, true, 2), (80, true, 2), (81, true, 21), (82, true, 40), (83, true, 2), (84, true, 14), (85, true, 30), (86, true, 21), (87, true, 42), (88, true, 21), (89, true, 42), (90, true, 2), (91, true, 8), (92, true, 36), (95, true, 44), (96, true, 2), (97, true, 44), (98, true, 44), (99, true, 44), (100, true, 2), (101, true, 19), (103, true, 42), (104, true, 42), (105, true, 40), (106, true, 42), (107, true, 42), (108, false, 460), (110, true, 42), (111, true, 42), (112, true, 42), (113, true, 42), (114, true, 42), (115, true, 42), (116, true, 40), (117, false, 236)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse91_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf183 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse91)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (13, true, 12), (18, true, 12), (19, true, 11), (21, true, 11), (22, true, 11), (26, true, 12), (29, true, 12), (31, true, 12), (32, true, 12), (33, true, 22), (34, true, 22), (36, true, 22), (37, true, 22), (43, true, 12), (44, true, 11), (47, true, 11), (48, true, 11), (51, true, 12), (55, true, 12), (58, true, 2), (59, true, 10), (61, true, 2), (63, true, 10), (64, true, 11), (66, true, 11), (67, true, 11), (70, true, 10), (71, true, 2), (75, true, 12), (77, true, 12), (78, true, 12), (81, true, 11), (82, true, 22), (84, true, 8), (85, true, 4), (86, true, 11), (87, true, 22), (88, true, 11), (89, true, 22), (92, true, 12), (93, true, 4), (94, true, 8), (97, true, 12), (98, true, 12), (99, true, 12), (101, true, 1), (102, true, 10), (103, true, 22), (104, true, 22), (105, true, 22), (106, true, 22), (107, true, 22), (108, false, 120), (110, true, 22), (111, true, 22), (112, true, 22), (113, true, 22), (114, true, 22), (115, true, 22), (116, true, 22), (117, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse91_subset r hr


end ProofLab.Erdos1011N41
