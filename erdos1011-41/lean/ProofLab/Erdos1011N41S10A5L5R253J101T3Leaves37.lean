import ProofLab.Erdos1011N41S10A5L5R253J101T3Sparse37

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf74 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse37)
    (cert := [(0, true, 2), (2, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (8, true, 2), (9, true, 2), (11, true, 1), (12, true, 1), (19, true, 2), (23, true, 1), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 2), (34, true, 2), (35, true, 2), (37, true, 1), (38, true, 1), (46, true, 2), (48, true, 1), (50, true, 1), (53, true, 1), (55, true, 2), (56, true, 1), (57, true, 2), (59, true, 1), (64, true, 2), (68, true, 2), (71, true, 2), (73, true, 2), (78, true, 2), (79, true, 1), (81, true, 2), (82, true, 1), (85, true, 1), (86, true, 2), (87, true, 2), (88, true, 2), (89, true, 2), (90, true, 2), (91, true, 2), (94, true, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse37_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf75 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse37)
    (cert := [(1, true, 30), (3, true, 30), (4, true, 30), (6, true, 30), (7, true, 30), (8, true, 30), (9, true, 30), (10, true, 8), (11, true, 15), (13, true, 15), (14, true, 8), (15, true, 8), (16, true, 8), (17, true, 8), (18, true, 8), (19, true, 6), (20, true, 30), (21, true, 2), (22, true, 15), (24, true, 30), (25, true, 30), (26, true, 30), (27, true, 30), (28, true, 30), (29, true, 30), (36, true, 170), (37, true, 15), (39, true, 15), (40, true, 8), (41, true, 8), (42, true, 8), (43, true, 8), (44, true, 8), (45, true, 38), (47, true, 15), (49, true, 8), (51, true, 15), (52, true, 15), (53, true, 15), (54, true, 15), (56, true, 15), (57, true, 15), (58, true, 15), (59, true, 15), (60, true, 8), (61, true, 8), (62, true, 8), (63, true, 38), (65, true, 8), (66, true, 8), (67, true, 8), (68, true, 38), (69, true, 8), (70, true, 38), (72, true, 22), (74, true, 4), (75, true, 12), (76, true, 6), (77, true, 22), (78, true, 10), (80, true, 15), (81, true, 15), (83, true, 30), (84, true, 8), (85, true, 7), (87, true, 30), (88, true, 30), (89, true, 22), (90, true, 30), (91, true, 30), (92, false, 170), (93, true, 180)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse37_subset r hr


end ProofLab.Erdos1011N41
