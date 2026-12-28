import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse75

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf150 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse75)
    (cert := [(0, true, 60), (3, true, 60), (4, true, 60), (5, true, 60), (6, true, 60), (7, true, 60), (9, true, 60), (10, true, 60), (11, true, 50), (12, true, 18), (13, true, 18), (14, true, 30), (15, true, 60), (16, true, 20), (17, true, 50), (18, true, 60), (19, true, 10), (20, true, 60), (21, true, 40), (23, true, 18), (25, true, 18), (26, true, 18), (27, true, 18), (29, true, 18), (30, true, 60), (32, true, 60), (33, true, 60), (34, true, 18), (35, true, 30), (36, true, 60), (37, true, 20), (38, true, 10), (39, true, 60), (40, true, 40), (41, true, 50), (42, true, 60), (43, true, 6), (45, true, 12), (47, true, 18), (48, true, 18), (50, true, 12), (52, true, 6), (53, true, 1270), (56, true, 110), (58, true, 110), (61, true, 110), (63, true, 18), (65, true, 18), (67, true, 18), (69, true, 18), (71, true, 220), (72, true, 6), (73, true, 12), (76, true, 220), (78, true, 110), (81, true, 220), (83, true, 110), (85, true, 18), (87, true, 18), (88, true, 12), (90, true, 6), (92, true, 18), (93, true, 12), (94, true, 6), (96, true, 18), (97, true, 37), (98, true, 60), (99, true, 60), (100, true, 60), (101, true, 60), (102, true, 60), (104, false, 18), (106, true, 120), (107, true, 60), (111, false, 1270)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse75_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf151 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse75)
    (cert := [(0, true, 2), (1, true, 1), (2, true, 11), (3, true, 2), (5, true, 11), (6, true, 2), (7, true, 2), (8, true, 1), (10, true, 2), (12, true, 2), (13, true, 2), (15, true, 2), (18, true, 2), (21, true, 2), (22, true, 1), (24, true, 1), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 23), (29, true, 12), (30, true, 2), (31, true, 11), (32, true, 2), (33, true, 2), (34, true, 2), (35, true, 2), (38, true, 2), (41, true, 2), (44, true, 2), (46, true, 2), (49, true, 2), (51, true, 2), (54, true, 11), (55, true, 2), (57, true, 2), (59, true, 9), (60, true, 2), (62, true, 2), (64, true, 2), (66, true, 2), (68, true, 2), (70, true, 4), (74, true, 2), (75, true, 4), (77, true, 2), (79, true, 2), (80, true, 2), (82, true, 2), (84, true, 2), (86, true, 2), (89, true, 2), (91, true, 2), (93, true, 2), (95, true, 1), (98, true, 2), (99, true, 2), (100, true, 2), (101, true, 2), (102, true, 2), (103, false, 23), (104, false, 12), (106, true, 15), (107, true, 2), (108, false, 9), (111, true, 11)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse75_subset r hr


end ProofLab.Erdos1011N41
