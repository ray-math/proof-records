import ProofLab.Erdos1011N41S10A5L5R253J101T4Sparse36

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t4_leaf72 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t4_sparse36)
    (cert := [(0, true, 7), (1, true, 7), (3, true, 5), (4, true, 12), (7, true, 10), (8, true, 12), (9, true, 3), (10, true, 2), (11, true, 2), (12, true, 12), (13, true, 12), (14, true, 10), (15, true, 2), (16, true, 2), (18, true, 12), (19, true, 14), (21, true, 2), (22, true, 12), (25, true, 2), (27, true, 12), (28, true, 12), (29, true, 10), (30, true, 4), (31, true, 44), (34, true, 12), (35, true, 2), (37, true, 3), (38, true, 11), (40, true, 12), (41, true, 54), (42, true, 12), (43, true, 2), (45, true, 28), (49, true, 12), (50, true, 2), (51, true, 28), (53, true, 6), (55, true, 8), (56, true, 2), (58, true, 12), (59, true, 2), (60, true, 12), (62, true, 12), (63, true, 2), (65, true, 2), (67, true, 12), (68, true, 12), (69, true, 2), (70, true, 12), (71, true, 13), (74, true, 3), (75, true, 9), (76, true, 5), (77, true, 14), (79, true, 7), (80, true, 12), (81, true, 12), (82, true, 10), (83, true, 2), (85, true, 12), (86, true, 66), (87, false, 58)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t4_sparse36_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t4_leaf73 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t4_sparse36)
    (cert := [(2, true, 12), (5, true, 7), (6, true, 5), (7, true, 10), (8, true, 12), (9, true, 10), (11, true, 2), (12, true, 12), (13, true, 12), (14, true, 5), (15, true, 2), (17, true, 8), (18, true, 6), (20, true, 14), (23, true, 4), (24, true, 10), (26, true, 4), (27, true, 10), (28, true, 12), (29, true, 2), (30, true, 12), (32, true, 12), (33, true, 56), (34, true, 2), (36, true, 12), (37, true, 12), (39, true, 2), (40, true, 12), (43, true, 14), (44, true, 10), (46, true, 6), (47, true, 12), (48, true, 44), (52, true, 28), (54, true, 8), (55, true, 6), (56, true, 12), (57, true, 2), (60, true, 8), (61, true, 6), (62, true, 12), (63, true, 2), (64, true, 12), (66, true, 2), (69, true, 14), (72, true, 2), (73, true, 10), (74, true, 16), (75, true, 2), (76, true, 12), (78, true, 14), (79, true, 7), (80, true, 5), (81, true, 7), (82, true, 12), (83, true, 7), (84, true, 12), (85, true, 12), (86, true, 12), (87, true, 54), (88, false, 58)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t4_sparse36_subset r hr


end ProofLab.Erdos1011N41
