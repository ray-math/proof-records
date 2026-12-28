import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse19

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf38 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse19)
    (cert := [(0, true, 18), (1, true, 18), (2, true, 18), (5, true, 18), (6, true, 18), (7, true, 18), (8, true, 18), (11, true, 15), (12, true, 15), (13, true, 18), (14, true, 18), (15, true, 18), (16, true, 18), (17, true, 16), (18, true, 2), (21, true, 18), (22, true, 18), (23, true, 3), (24, true, 3), (25, true, 3), (26, true, 6), (29, true, 15), (31, true, 15), (33, true, 12), (34, true, 3), (36, true, 84), (37, true, 54), (39, true, 69), (41, true, 15), (42, true, 18), (43, true, 16), (44, true, 2), (47, true, 18), (48, true, 3), (49, true, 12), (51, true, 15), (53, true, 12), (54, true, 3), (55, true, 15), (56, true, 18), (57, true, 18), (59, true, 18), (60, true, 15), (63, true, 15), (64, true, 15), (65, true, 15), (67, true, 4), (68, true, 2), (69, true, 10), (70, true, 20), (72, true, 15), (73, true, 4), (74, true, 2), (75, true, 10), (76, true, 20), (77, true, 2), (78, true, 20), (81, true, 36), (82, true, 15), (83, true, 15), (84, true, 15), (86, true, 15), (87, true, 15), (88, true, 6), (89, true, 3), (90, true, 18), (91, true, 18), (92, true, 18), (94, true, 72), (97, false, 84), (98, false, 69), (102, false, 72), (105, false, 18), (106, false, 54)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse19_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf39 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse19)
    (cert := [(1, true, 6), (2, true, 6), (3, true, 6), (4, true, 6), (5, true, 6), (7, true, 6), (8, true, 6), (9, true, 1), (10, true, 1), (11, true, 3), (12, true, 5), (13, true, 6), (15, true, 6), (16, true, 6), (19, true, 6), (20, true, 6), (22, true, 6), (26, true, 5), (27, true, 1), (28, true, 1), (30, true, 3), (31, true, 5), (32, true, 5), (35, true, 13), (36, true, 24), (38, true, 18), (39, true, 14), (40, true, 5), (42, true, 6), (45, true, 6), (46, true, 12), (49, true, 5), (50, true, 5), (52, true, 5), (55, true, 5), (56, true, 6), (57, true, 6), (58, true, 6), (61, true, 5), (62, true, 5), (64, true, 5), (66, true, 5), (67, true, 6), (70, true, 6), (71, true, 5), (76, true, 12), (79, true, 6), (80, true, 12), (82, true, 5), (83, true, 5), (84, true, 4), (85, true, 1), (86, true, 5), (87, true, 5), (88, true, 2), (89, true, 1), (90, true, 6), (91, true, 6), (92, true, 6), (93, true, 6), (94, true, 18), (96, false, 13), (97, false, 24), (98, false, 14), (102, false, 18), (105, false, 6), (106, true, 18), (107, false, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse19_subset r hr


end ProofLab.Erdos1011N41
