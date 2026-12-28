import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse163

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf326 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse163)
    (cert := [(1, true, 10), (3, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (10, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 10), (18, true, 6), (19, true, 10), (20, true, 4), (23, true, 4), (25, true, 10), (27, true, 10), (29, true, 10), (31, true, 4), (33, true, 4), (35, true, 4), (37, true, 4), (38, true, 10), (39, true, 40), (40, true, 10), (42, true, 4), (43, true, 10), (44, true, 10), (45, true, 152), (46, true, 10), (47, true, 10), (48, true, 4), (49, true, 4), (50, true, 4), (52, true, 4), (53, true, 152), (55, true, 10), (56, true, 10), (58, true, 10), (60, true, 4), (61, true, 4), (62, true, 2), (63, true, 2), (64, true, 4), (65, true, 142), (70, true, 20), (71, true, 4), (73, true, 20), (75, true, 10), (77, true, 20), (78, true, 10), (80, true, 4), (81, true, 4), (83, true, 4), (84, true, 4), (86, true, 4), (88, true, 4), (89, true, 1), (90, true, 10), (93, true, 10), (94, true, 10), (95, true, 10), (96, true, 10), (98, false, 40), (99, true, 10), (100, true, 162), (103, false, 142), (104, true, 152)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse163_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf327 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse163)
    (cert := [(0, true, 2), (2, true, 10), (4, true, 2), (6, true, 18), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 18), (16, true, 2), (17, true, 2), (21, true, 2), (22, true, 2), (24, true, 2), (26, true, 2), (28, true, 2), (30, true, 2), (32, true, 2), (34, true, 2), (36, true, 2), (38, true, 22), (39, true, 36), (41, true, 4), (42, true, 2), (43, true, 2), (44, true, 22), (46, true, 2), (47, true, 2), (48, true, 2), (49, true, 2), (51, true, 2), (52, true, 2), (54, true, 20), (55, true, 2), (56, true, 2), (57, true, 16), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 2), (64, true, 2), (66, true, 2), (67, true, 2), (68, true, 38), (69, true, 4), (71, true, 2), (72, true, 4), (74, true, 2), (76, true, 4), (78, true, 2), (79, true, 2), (81, true, 2), (82, true, 2), (84, true, 2), (85, true, 2), (87, true, 1), (90, true, 2), (91, true, 2), (92, true, 2), (93, true, 2), (94, true, 2), (95, true, 2), (96, true, 22), (98, false, 36), (100, true, 22), (102, false, 4), (103, true, 42), (104, false, 16), (105, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse163_subset r hr


end ProofLab.Erdos1011N41
