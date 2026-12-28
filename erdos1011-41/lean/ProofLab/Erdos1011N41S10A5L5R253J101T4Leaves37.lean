import ProofLab.Erdos1011N41S10A5L5R253J101T4Sparse37

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t4_leaf74 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t4_sparse37)
    (cert := [(0, true, 2), (2, true, 6), (3, true, 6), (4, true, 6), (5, true, 6), (6, true, 6), (7, true, 6), (8, true, 6), (9, true, 6), (11, true, 6), (12, true, 6), (14, true, 6), (16, true, 6), (24, true, 4), (27, true, 6), (28, true, 6), (30, true, 6), (32, true, 6), (41, true, 4), (42, true, 6), (44, true, 6), (45, true, 48), (48, true, 6), (50, true, 12), (51, true, 6), (52, true, 30), (53, true, 6), (54, true, 6), (60, true, 2), (61, true, 2), (66, true, 2), (68, true, 2), (70, true, 4), (71, true, 4), (73, true, 4), (74, true, 42), (76, true, 12), (78, true, 6), (79, true, 6), (80, true, 1), (81, true, 2), (84, true, 6), (85, true, 4), (87, true, 6), (88, true, 6), (89, true, 6), (90, true, 6), (91, true, 54), (93, true, 30), (94, false, 48)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t4_sparse37_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t4_leaf75 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t4_sparse37)
    (cert := [(1, true, 10), (2, true, 10), (4, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (13, true, 6), (14, true, 5), (15, true, 5), (17, true, 2), (18, true, 4), (19, true, 6), (20, true, 6), (21, true, 6), (22, true, 6), (23, true, 10), (24, true, 2), (25, true, 4), (26, true, 5), (28, true, 10), (29, true, 62), (30, true, 5), (31, true, 10), (32, true, 5), (33, true, 68), (34, true, 6), (35, true, 6), (36, true, 6), (37, true, 4), (38, true, 2), (39, true, 6), (40, true, 16), (43, true, 5), (44, true, 10), (46, true, 6), (47, true, 5), (49, true, 5), (50, true, 10), (51, true, 5), (55, true, 10), (56, true, 5), (57, true, 6), (58, true, 6), (59, true, 6), (60, true, 16), (62, true, 6), (63, true, 2), (64, true, 4), (65, true, 6), (67, true, 16), (69, true, 6), (70, true, 16), (72, true, 16), (73, true, 16), (75, true, 5), (76, true, 5), (77, true, 10), (82, true, 1), (83, true, 4), (84, true, 4), (85, true, 10), (86, true, 10), (87, true, 10), (89, true, 10), (90, true, 10), (91, true, 10), (92, true, 10), (95, false, 62), (96, false, 68)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t4_sparse37_subset r hr


end ProofLab.Erdos1011N41
