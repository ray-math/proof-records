import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse125

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf250 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse125)
    (cert := [(0, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (8, true, 22), (9, true, 22), (11, true, 14), (14, true, 14), (16, true, 11), (17, true, 11), (19, true, 11), (20, true, 2), (21, true, 12), (27, true, 14), (29, true, 14), (31, true, 14), (33, true, 22), (34, true, 22), (35, true, 6), (36, true, 8), (37, true, 11), (40, true, 11), (41, true, 11), (42, true, 14), (44, true, 22), (45, true, 22), (46, true, 22), (47, true, 6), (49, true, 8), (50, true, 14), (52, true, 14), (54, true, 11), (55, true, 11), (60, true, 11), (61, true, 6), (62, true, 8), (64, true, 14), (66, true, 14), (68, true, 14), (69, true, 22), (71, true, 11), (73, true, 2), (75, true, 10), (76, true, 2), (77, true, 11), (78, true, 11), (79, true, 11), (86, true, 22), (87, true, 11), (89, true, 14), (91, true, 14), (93, true, 14), (97, true, 14), (100, true, 14), (102, true, 3), (103, true, 8), (104, true, 22), (105, true, 22), (107, true, 22), (108, true, 22), (109, true, 22), (110, false, 140), (111, true, 22), (112, true, 22), (113, true, 22), (114, true, 22), (115, true, 22), (118, true, 66)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse125_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf251 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse125)
    (cert := [(1, true, 12), (2, true, 12), (3, true, 12), (7, true, 12), (8, true, 12), (9, true, 12), (10, true, 30), (12, true, 42), (13, true, 42), (15, true, 42), (18, true, 42), (19, true, 42), (22, true, 42), (23, true, 12), (24, true, 12), (25, true, 6), (26, true, 12), (28, true, 42), (30, true, 42), (32, true, 156), (36, true, 42), (38, true, 42), (39, true, 30), (40, true, 12), (41, true, 42), (43, true, 42), (48, true, 42), (51, true, 42), (52, true, 42), (53, true, 10), (54, true, 32), (56, true, 40), (57, true, 2), (58, true, 12), (59, true, 12), (60, true, 18), (62, true, 42), (63, true, 42), (65, true, 42), (67, true, 42), (70, true, 42), (71, true, 32), (72, true, 10), (74, true, 42), (77, true, 22), (78, true, 10), (80, true, 52), (81, true, 40), (82, true, 52), (83, true, 10), (84, true, 20), (85, true, 84), (88, true, 42), (90, true, 42), (91, true, 42), (92, true, 42), (94, true, 12), (95, true, 6), (96, true, 12), (98, true, 12), (99, true, 42), (101, true, 21), (106, true, 12), (107, true, 12), (108, true, 12), (109, true, 12), (110, true, 12), (111, false, 30), (113, false, 156), (114, false, 366), (115, false, 72), (116, false, 156), (117, false, 156)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse125_subset r hr


end ProofLab.Erdos1011N41
