import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse39

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf78 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse39)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 4), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 4), (19, true, 1), (20, true, 2), (22, true, 1), (23, true, 1), (24, true, 2), (25, true, 2), (26, true, 4), (27, true, 2), (28, true, 2), (29, true, 4), (30, true, 2), (31, true, 4), (32, true, 4), (33, true, 22), (35, true, 2), (36, true, 2), (37, true, 2), (39, true, 2), (41, true, 2), (44, true, 2), (45, true, 4), (48, true, 1), (49, true, 2), (51, true, 1), (52, true, 1), (54, true, 2), (56, true, 2), (58, true, 4), (60, true, 2), (61, true, 2), (62, true, 4), (63, true, 2), (64, true, 4), (65, true, 4), (66, true, 1), (67, true, 2), (68, true, 1), (69, true, 1), (70, true, 2), (71, true, 2), (72, true, 4), (73, true, 2), (74, true, 2), (75, true, 4), (76, true, 2), (77, true, 4), (78, true, 4), (80, true, 2), (81, true, 1), (82, true, 1), (83, true, 1), (84, true, 2), (86, true, 4), (88, true, 1), (89, true, 1), (90, true, 1), (91, true, 1), (92, true, 2), (93, true, 2), (94, true, 4), (95, true, 4), (96, true, 2), (97, true, 4), (98, true, 4), (99, true, 4), (100, true, 1), (103, true, 2), (104, true, 2), (105, true, 2), (106, true, 2), (108, true, 2), (109, false, 22), (111, true, 2), (112, false, 50), (114, true, 2), (115, false, 44), (116, true, 4), (117, false, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse39_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf79 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse39)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 12), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 12), (19, true, 5), (21, true, 2), (22, true, 5), (23, true, 5), (24, true, 2), (25, true, 2), (26, true, 12), (27, true, 2), (28, true, 2), (29, true, 12), (30, true, 2), (31, true, 12), (32, true, 12), (34, true, 10), (35, true, 10), (36, true, 10), (38, true, 2), (40, true, 2), (42, true, 2), (43, true, 2), (46, true, 6), (47, true, 6), (48, true, 5), (50, true, 2), (51, true, 5), (52, true, 5), (53, true, 2), (55, true, 2), (57, true, 8), (59, true, 4), (60, true, 2), (61, true, 2), (62, true, 12), (63, true, 2), (64, true, 12), (65, true, 12), (66, true, 5), (67, true, 2), (68, true, 5), (69, true, 5), (70, true, 2), (71, true, 2), (72, true, 12), (73, true, 2), (74, true, 2), (75, true, 12), (76, true, 2), (77, true, 12), (78, true, 12), (79, true, 2), (81, true, 5), (82, true, 5), (83, true, 5), (84, true, 2), (85, true, 6), (87, true, 6), (88, true, 5), (89, true, 5), (90, true, 5), (91, true, 5), (92, true, 10), (93, true, 2), (94, true, 12), (95, true, 12), (96, true, 2), (97, true, 12), (98, true, 12), (99, true, 12), (101, true, 2), (102, true, 3), (103, true, 10), (104, true, 10), (105, true, 10), (106, true, 10), (107, true, 8), (108, true, 10), (109, false, 38), (111, true, 10), (112, false, 114), (114, true, 10), (115, false, 108), (116, true, 20), (117, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse39_subset r hr


end ProofLab.Erdos1011N41
