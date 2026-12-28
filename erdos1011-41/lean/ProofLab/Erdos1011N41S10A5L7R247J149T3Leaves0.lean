import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(686, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(686, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse0)
    (cert := [(0, true, 10), (2, true, 10), (3, true, 10), (4, true, 145), (7, true, 10), (9, true, 90), (11, true, 10), (12, true, 10), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 20), (18, true, 14), (19, true, 14), (20, true, 2), (21, true, 10), (22, true, 10), (23, true, 10), (24, true, 14), (25, true, 2), (26, true, 14), (27, true, 4), (28, true, 4), (29, true, 10), (30, true, 10), (32, true, 10), (33, true, 265), (36, true, 30), (37, true, 125), (39, true, 30), (40, true, 110), (42, true, 30), (43, true, 30), (45, true, 30), (46, true, 40), (47, true, 10), (48, true, 10), (50, true, 30), (52, true, 30), (56, true, 60), (57, true, 25), (59, true, 5), (60, true, 30), (62, true, 60), (64, true, 30), (65, true, 30), (68, true, 10), (69, true, 10), (70, true, 10), (72, true, 30), (75, true, 10), (76, true, 10), (77, true, 10), (78, true, 15), (80, true, 10), (82, true, 10), (83, true, 10), (84, true, 10), (85, false, 110), (86, false, 125), (88, false, 265)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse0_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(686, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(686, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse0)
    (cert := [(0, true, 10), (1, true, 2), (2, true, 10), (5, true, 10), (6, true, 8), (8, true, 2), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (16, true, 10), (19, true, 10), (22, true, 4), (23, true, 6), (26, true, 10), (31, true, 8), (34, true, 10), (35, true, 62), (36, true, 10), (38, true, 2), (39, true, 8), (41, true, 10), (44, true, 8), (45, true, 10), (46, true, 20), (49, true, 8), (51, true, 6), (52, true, 4), (53, true, 2), (54, true, 12), (55, true, 10), (58, true, 10), (60, true, 10), (61, true, 8), (63, true, 12), (64, true, 10), (66, true, 4), (67, true, 4), (68, true, 8), (71, true, 2), (73, true, 6), (74, true, 6), (76, true, 2), (78, true, 4), (79, true, 1), (80, true, 10), (81, true, 10), (82, true, 10), (84, true, 10), (88, true, 10), (89, false, 62)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse0_subset r hr


end ProofLab.Erdos1011N41
