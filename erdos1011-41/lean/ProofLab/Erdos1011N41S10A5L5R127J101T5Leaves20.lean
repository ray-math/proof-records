import ProofLab.Erdos1011N41S10A5L5R127J101T5Sparse20

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf40 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse20)
    (cert := [(0, true, 50), (1, true, 50), (5, true, 18), (6, true, 187), (7, true, 50), (8, true, 16), (9, true, 22), (10, true, 50), (13, true, 34), (14, true, 50), (15, true, 40), (17, true, 50), (18, true, 50), (19, true, 10), (20, true, 16), (21, true, 16), (23, true, 50), (24, true, 10), (25, true, 10), (26, true, 50), (28, true, 10), (29, true, 50), (30, true, 12), (31, true, 4), (34, true, 16), (35, true, 16), (38, true, 16), (40, true, 50), (41, true, 50), (42, true, 237), (45, true, 50), (46, true, 16), (47, true, 60), (50, true, 60), (52, true, 50), (53, true, 10), (54, true, 16), (56, true, 16), (58, true, 16), (60, true, 10), (61, true, 6), (64, true, 60), (65, true, 60), (67, true, 50), (68, true, 10), (69, true, 16), (72, true, 16), (73, true, 16), (75, true, 16), (77, true, 120), (79, true, 16), (81, true, 120), (83, true, 13), (85, true, 47), (86, true, 40), (88, true, 40), (89, true, 40), (91, true, 14), (92, true, 2), (93, true, 16), (95, true, 2), (97, true, 14), (99, true, 12), (100, true, 4), (102, true, 16), (104, true, 16), (105, true, 14), (106, true, 50), (107, true, 50), (109, true, 34), (110, true, 50), (111, true, 50), (114, true, 50), (115, true, 50), (116, true, 50), (117, false, 60), (118, false, 237)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse20_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf41 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse20)
    (cert := [(0, true, 38), (1, true, 38), (2, true, 8), (3, true, 8), (4, true, 38), (6, true, 96), (10, true, 38), (11, true, 30), (12, true, 30), (14, true, 38), (15, true, 38), (16, true, 38), (17, true, 38), (18, true, 38), (20, true, 8), (22, true, 8), (23, true, 38), (25, true, 18), (27, true, 20), (28, true, 38), (32, true, 8), (33, true, 8), (36, true, 6), (37, true, 2), (39, true, 8), (40, true, 38), (41, true, 38), (43, true, 172), (44, true, 172), (45, true, 38), (46, true, 8), (48, true, 38), (49, true, 38), (51, true, 134), (52, true, 38), (55, true, 8), (57, true, 8), (59, true, 8), (62, true, 8), (63, true, 38), (66, true, 38), (67, true, 38), (70, true, 8), (71, true, 8), (74, true, 8), (76, true, 8), (78, true, 76), (79, true, 8), (80, true, 76), (82, true, 36), (84, true, 2), (87, true, 18), (88, true, 58), (90, true, 8), (94, true, 8), (96, true, 6), (98, true, 2), (100, true, 4), (101, true, 4), (103, true, 8), (104, true, 8), (105, true, 11), (106, true, 30), (107, true, 30), (108, true, 38), (109, true, 38), (110, true, 38), (111, true, 38), (114, true, 38), (115, true, 38), (116, true, 38), (117, false, 38), (118, true, 344), (119, false, 134)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse20_subset r hr


end ProofLab.Erdos1011N41
