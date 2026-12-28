import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse317

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf634 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1349, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1353, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1349, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1353, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse317)
    (cert := [(1, true, 6), (2, true, 6), (3, true, 6), (4, true, 6), (5, true, 6), (8, true, 6), (9, true, 6), (10, true, 6), (11, true, 6), (12, true, 6), (13, true, 2), (14, true, 2), (15, true, 3), (16, true, 3), (18, true, 3), (21, true, 4), (22, true, 4), (23, true, 4), (25, true, 4), (27, true, 34), (28, true, 6), (30, true, 10), (31, true, 6), (32, true, 4), (33, true, 3), (34, true, 6), (37, true, 3), (38, true, 3), (39, true, 4), (40, true, 4), (41, true, 4), (42, true, 4), (43, true, 3), (46, true, 3), (48, true, 3), (50, true, 4), (52, true, 4), (53, true, 4), (54, true, 4), (55, true, 6), (56, true, 6), (57, true, 6), (58, true, 6), (60, true, 3), (62, true, 4), (63, true, 3), (64, true, 3), (65, true, 3), (70, true, 3), (71, true, 6), (73, true, 4), (74, true, 4), (75, true, 4), (76, true, 2), (77, true, 2), (78, true, 4), (80, true, 1), (81, true, 2), (82, true, 6), (85, true, 6), (86, true, 6), (87, true, 6), (88, true, 14), (90, false, 34), (91, true, 6), (92, false, 10), (93, true, 6), (94, true, 18), (96, true, 6), (97, false, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse317_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf635 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1349, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1353, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1349, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1353, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse317)
    (cert := [(0, true, 18), (2, true, 18), (6, true, 18), (7, true, 18), (8, true, 18), (9, true, 18), (10, true, 18), (14, true, 18), (15, true, 18), (16, true, 12), (17, true, 6), (19, true, 18), (20, true, 18), (22, true, 18), (24, true, 18), (26, true, 18), (27, true, 144), (29, true, 36), (30, true, 72), (31, true, 18), (32, true, 18), (33, true, 18), (34, true, 18), (35, true, 18), (36, true, 8), (37, true, 10), (38, true, 18), (39, true, 18), (40, true, 18), (41, true, 18), (42, true, 18), (44, true, 2), (45, true, 16), (46, true, 8), (47, true, 10), (49, true, 18), (51, true, 18), (52, true, 18), (53, true, 18), (54, true, 18), (58, true, 20), (59, true, 2), (61, true, 14), (62, true, 18), (64, true, 12), (66, true, 20), (67, true, 4), (68, true, 2), (69, true, 20), (71, true, 36), (72, true, 18), (73, true, 18), (74, true, 18), (75, true, 18), (76, true, 18), (78, true, 18), (79, true, 9), (83, true, 18), (84, true, 18), (86, true, 18), (87, true, 18), (90, false, 144), (92, false, 72), (93, true, 18), (96, true, 36), (98, false, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse317_subset r hr


end ProofLab.Erdos1011N41
