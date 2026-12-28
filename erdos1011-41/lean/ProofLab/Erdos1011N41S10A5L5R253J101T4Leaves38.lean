import ProofLab.Erdos1011N41S10A5L5R253J101T4Sparse38

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t4_leaf76 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t4_sparse38)
    (cert := [(0, true, 30), (1, true, 30), (2, true, 30), (3, true, 30), (4, true, 30), (5, true, 30), (6, true, 30), (7, true, 30), (8, true, 8), (9, true, 15), (10, true, 15), (11, true, 8), (13, true, 8), (14, true, 8), (15, true, 8), (17, true, 8), (18, true, 10), (19, true, 14), (21, true, 14), (22, true, 15), (23, true, 30), (24, true, 170), (26, true, 15), (27, true, 30), (28, true, 15), (30, true, 30), (31, true, 8), (33, true, 8), (36, true, 8), (37, true, 8), (38, true, 8), (40, true, 38), (42, true, 15), (43, true, 30), (45, true, 8), (46, true, 15), (47, true, 15), (48, true, 30), (49, true, 15), (50, true, 30), (51, true, 15), (52, true, 8), (54, true, 8), (55, true, 8), (57, true, 38), (59, true, 8), (60, true, 8), (62, true, 8), (64, true, 38), (67, true, 8), (68, true, 4), (69, true, 20), (71, true, 14), (72, true, 6), (73, true, 22), (74, true, 10), (76, true, 38), (78, true, 15), (79, true, 15), (80, true, 30), (81, true, 8), (82, true, 7), (83, true, 22), (84, true, 30), (85, true, 30), (86, true, 30), (87, true, 30), (88, true, 30), (89, true, 30), (90, true, 30), (93, false, 170), (94, true, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t4_sparse38_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t4_leaf77 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t4_sparse38)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 3), (9, true, 5), (10, true, 5), (12, true, 3), (13, true, 3), (14, true, 3), (15, true, 3), (16, true, 3), (18, true, 1), (19, true, 1), (20, true, 4), (21, true, 7), (22, true, 5), (23, true, 10), (25, true, 10), (26, true, 5), (27, true, 10), (28, true, 5), (29, true, 65), (32, true, 3), (34, true, 3), (35, true, 3), (37, true, 3), (39, true, 3), (41, true, 13), (42, true, 5), (43, true, 10), (44, true, 3), (46, true, 5), (47, true, 5), (48, true, 10), (49, true, 5), (50, true, 10), (51, true, 5), (53, true, 3), (54, true, 3), (56, true, 3), (58, true, 13), (59, true, 3), (60, true, 3), (61, true, 3), (63, true, 6), (65, true, 7), (66, true, 3), (70, true, 13), (72, true, 1), (73, true, 7), (75, true, 5), (77, true, 13), (78, true, 5), (79, true, 5), (80, true, 10), (81, true, 3), (82, true, 2), (83, true, 7), (84, true, 10), (85, true, 10), (86, true, 10), (87, true, 10), (88, true, 10), (89, true, 10), (90, true, 10), (93, true, 10), (94, false, 65)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t4_sparse38_subset r hr


end ProofLab.Erdos1011N41
