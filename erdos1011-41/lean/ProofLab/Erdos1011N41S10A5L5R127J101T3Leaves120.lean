import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse120

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf240 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse120)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 4), (8, true, 4), (9, true, 4), (10, true, 4), (11, true, 4), (12, true, 6), (13, true, 6), (14, true, 2), (15, true, 4), (16, true, 4), (17, true, 4), (18, true, 4), (19, true, 14), (20, true, 5), (21, true, 4), (22, true, 5), (23, true, 5), (25, true, 2), (26, true, 2), (28, true, 4), (31, true, 10), (32, true, 4), (33, true, 4), (34, true, 4), (35, true, 14), (36, true, 4), (37, true, 14), (38, true, 14), (39, true, 26), (40, true, 124), (43, true, 4), (45, true, 4), (46, true, 2), (47, true, 2), (48, true, 4), (51, true, 14), (52, true, 5), (54, true, 4), (55, true, 5), (56, true, 5), (57, true, 10), (58, true, 10), (60, true, 4), (62, true, 4), (64, true, 14), (66, true, 4), (67, true, 4), (70, true, 14), (71, true, 4), (72, true, 14), (73, true, 14), (77, true, 5), (79, true, 4), (80, true, 5), (81, true, 5), (82, true, 2), (83, true, 2), (84, true, 4), (87, true, 14), (88, true, 4), (89, true, 4), (90, true, 14), (91, true, 4), (92, true, 14), (93, true, 14), (94, true, 4), (95, true, 10), (96, true, 5), (98, true, 4), (100, true, 14), (101, true, 10), (102, true, 5), (103, true, 5), (104, true, 10), (106, true, 4), (107, true, 14), (109, true, 14), (111, true, 4), (112, true, 14), (113, true, 14), (114, true, 14), (115, true, 4), (116, true, 1), (117, true, 10), (118, true, 10), (119, true, 10), (120, true, 6), (121, true, 10), (122, false, 180), (123, true, 10), (124, true, 10), (125, true, 10), (126, false, 26), (128, true, 20), (129, false, 124)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse120_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf241 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse120)
    (cert := [(0, true, 38), (1, true, 38), (2, true, 38), (3, true, 38), (4, true, 38), (5, true, 38), (6, true, 38), (7, true, 8), (8, true, 8), (9, true, 8), (10, true, 8), (11, true, 8), (12, true, 22), (13, true, 4), (14, true, 20), (15, true, 8), (16, true, 8), (17, true, 8), (18, true, 8), (19, true, 46), (20, true, 19), (21, true, 8), (22, true, 19), (23, true, 19), (24, true, 8), (27, true, 8), (29, true, 22), (30, true, 10), (31, true, 14), (33, true, 8), (34, true, 8), (35, true, 46), (36, true, 8), (37, true, 46), (38, true, 46), (39, true, 356), (41, true, 38), (42, true, 8), (44, true, 8), (46, true, 8), (49, true, 8), (50, true, 46), (52, true, 19), (53, true, 8), (55, true, 19), (56, true, 19), (57, true, 38), (58, true, 38), (59, true, 8), (61, true, 8), (63, true, 46), (65, true, 8), (68, true, 8), (69, true, 46), (71, true, 8), (72, true, 46), (74, true, 30), (75, true, 2), (76, true, 14), (77, true, 19), (78, true, 8), (80, true, 19), (81, true, 19), (82, true, 8), (85, true, 8), (86, true, 46), (88, true, 8), (89, true, 8), (90, true, 46), (91, true, 8), (92, true, 46), (93, true, 46), (94, true, 8), (95, true, 38), (96, true, 19), (97, true, 8), (99, true, 46), (101, true, 38), (102, true, 19), (103, true, 19), (104, true, 38), (105, true, 8), (107, true, 46), (108, true, 16), (110, true, 30), (111, true, 8), (112, true, 46), (113, true, 46), (114, true, 46), (115, true, 8), (116, true, 11), (117, true, 38), (118, true, 38), (119, true, 38), (120, true, 30), (121, true, 38), (122, false, 540), (123, true, 38), (124, true, 38), (125, true, 38), (126, false, 356), (128, true, 76), (129, true, 38)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse120_subset r hr


end ProofLab.Erdos1011N41
