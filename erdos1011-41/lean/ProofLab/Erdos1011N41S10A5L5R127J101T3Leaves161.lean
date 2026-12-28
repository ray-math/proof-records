import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse161

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf322 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse161)
    (cert := [(2, true, 2), (3, true, 38), (5, true, 36), (6, true, 19), (7, true, 38), (9, true, 38), (11, true, 38), (12, true, 19), (13, true, 38), (14, true, 38), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 40), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 16), (27, true, 24), (28, true, 19), (29, true, 2), (30, true, 19), (31, true, 19), (32, true, 2), (33, true, 2), (34, true, 40), (35, true, 2), (36, true, 2), (38, true, 34), (39, true, 6), (40, true, 2), (41, true, 40), (42, true, 40), (43, true, 38), (44, true, 298), (46, true, 38), (47, true, 2), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 40), (55, true, 19), (56, true, 2), (57, true, 19), (59, true, 19), (60, true, 2), (61, true, 2), (62, true, 40), (63, true, 2), (64, true, 2), (65, true, 40), (67, true, 2), (68, true, 40), (69, true, 40), (70, true, 19), (71, true, 2), (72, true, 19), (74, true, 19), (75, true, 2), (76, true, 2), (78, true, 40), (79, true, 2), (80, true, 2), (81, true, 40), (83, true, 2), (84, true, 10), (85, true, 30), (86, true, 40), (88, true, 2), (89, true, 19), (90, true, 19), (91, true, 19), (93, true, 2), (95, true, 40), (96, true, 38), (98, true, 19), (99, true, 19), (100, true, 38), (102, true, 2), (103, true, 40), (104, true, 40), (105, true, 2), (106, true, 38), (107, true, 2), (109, true, 40), (111, true, 40), (112, true, 2), (113, true, 17), (114, true, 38), (115, true, 36), (116, true, 38), (118, true, 38), (119, true, 38), (120, true, 38), (123, false, 420), (124, true, 38), (125, true, 38), (126, true, 38), (127, true, 38), (128, true, 38), (129, false, 298)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse161_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf323 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse161)
    (cert := [(0, true, 2), (1, true, 2), (4, true, 1), (8, true, 1), (9, true, 1), (10, true, 2), (11, true, 1), (13, true, 1), (14, true, 2), (15, true, 1), (21, true, 2), (26, true, 2), (28, true, 1), (30, true, 1), (31, true, 1), (34, true, 2), (37, true, 2), (41, true, 2), (42, true, 2), (43, true, 2), (45, true, 2), (46, true, 2), (48, true, 14), (53, true, 2), (54, true, 1), (58, true, 1), (59, true, 1), (62, true, 2), (66, true, 2), (68, true, 2), (69, true, 2), (70, true, 1), (72, true, 1), (73, true, 1), (77, true, 2), (82, true, 2), (85, true, 2), (87, true, 2), (89, true, 1), (90, true, 1), (92, true, 1), (94, true, 2), (96, true, 2), (97, true, 1), (99, true, 1), (100, true, 1), (101, true, 1), (103, true, 2), (104, true, 2), (108, true, 2), (110, true, 2), (111, true, 2), (113, true, 1), (114, true, 2), (115, true, 2), (116, true, 2), (117, true, 2), (118, true, 2), (119, true, 2), (120, true, 2), (123, false, 20), (124, true, 2), (125, true, 2), (126, true, 2), (127, true, 2), (128, true, 2), (129, true, 2), (130, false, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse161_subset r hr


end ProofLab.Erdos1011N41
