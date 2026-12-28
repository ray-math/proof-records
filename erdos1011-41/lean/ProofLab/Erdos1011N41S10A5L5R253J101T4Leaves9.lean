import ProofLab.Erdos1011N41S10A5L5R253J101T4Sparse9

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t4_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t4_sparse9)
    (cert := [(1, true, 1), (2, true, 1), (4, true, 1), (6, true, 1), (7, true, 1), (8, true, 1), (10, true, 3), (12, true, 2), (13, true, 2), (14, true, 4), (23, true, 4), (24, true, 1), (25, true, 3), (27, true, 3), (28, true, 4), (29, true, 4), (36, true, 4), (37, true, 4), (40, true, 2), (41, true, 2), (42, true, 5), (43, true, 3), (45, true, 1), (46, true, 1), (47, true, 2), (48, true, 8), (54, true, 4), (58, true, 4), (60, true, 4), (61, true, 1), (62, true, 1), (63, true, 1), (64, true, 1), (65, true, 1), (66, true, 1), (67, true, 1), (68, true, 1), (70, true, 3), (71, true, 1), (72, true, 1), (73, true, 2), (74, true, 5), (76, true, 4), (77, true, 5), (78, true, 3), (79, true, 4), (80, true, 2), (84, true, 1), (85, true, 1), (87, true, 1), (88, true, 1), (89, false, 3), (90, true, 1), (91, false, 15), (92, false, 19)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t4_sparse9_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t4_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t4_sparse9)
    (cert := [(0, true, 6), (1, true, 6), (3, true, 6), (4, true, 6), (5, true, 6), (7, true, 6), (8, true, 6), (9, true, 6), (11, true, 5), (13, true, 3), (15, true, 3), (16, true, 5), (17, true, 5), (18, true, 5), (19, true, 4), (20, true, 1), (21, true, 1), (22, true, 4), (23, true, 11), (26, true, 3), (27, true, 20), (28, true, 3), (30, true, 3), (31, true, 5), (32, true, 5), (33, true, 5), (34, true, 5), (35, true, 5), (36, true, 11), (38, true, 3), (39, true, 5), (41, true, 3), (43, true, 3), (44, true, 6), (46, true, 3), (49, true, 6), (50, true, 3), (51, true, 5), (52, true, 5), (53, true, 5), (54, true, 11), (55, true, 5), (56, true, 5), (57, true, 5), (58, true, 11), (59, true, 5), (60, true, 11), (61, true, 11), (65, true, 6), (66, true, 1), (67, true, 1), (68, true, 2), (69, true, 1), (70, true, 3), (74, true, 6), (75, true, 3), (81, true, 2), (82, true, 1), (83, true, 6), (84, true, 6), (85, true, 1), (86, true, 6), (88, true, 6), (89, false, 20), (90, true, 6), (91, false, 68), (92, true, 6), (93, false, 19)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t4_sparse9_subset r hr


end ProofLab.Erdos1011N41
