import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(686, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(686, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse1)
    (cert := [(0, true, 30), (1, true, 30), (2, true, 30), (4, true, 30), (5, true, 30), (6, true, 30), (7, true, 30), (8, true, 150), (9, true, 28), (11, true, 30), (12, true, 30), (13, true, 30), (14, true, 30), (15, true, 2), (16, true, 30), (17, true, 30), (18, true, 2), (19, true, 30), (20, true, 30), (21, true, 30), (22, true, 30), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 24), (28, true, 28), (29, true, 10), (30, true, 30), (31, true, 315), (32, true, 230), (34, true, 60), (36, true, 2), (37, true, 255), (38, true, 60), (39, true, 210), (41, true, 60), (42, true, 2), (43, true, 2), (44, true, 2), (45, true, 2), (46, true, 62), (48, true, 60), (49, true, 2), (50, true, 2), (51, true, 60), (53, true, 30), (54, true, 30), (55, true, 2), (56, true, 2), (57, true, 62), (59, true, 60), (60, true, 120), (61, true, 45), (62, true, 15), (63, true, 60), (64, true, 120), (65, true, 60), (66, true, 2), (67, true, 2), (69, true, 62), (70, true, 2), (71, true, 24), (72, true, 30), (73, true, 8), (74, true, 2), (75, true, 30), (76, true, 10), (77, true, 22), (78, true, 62), (80, true, 2), (81, true, 28), (82, true, 30), (83, true, 30), (84, true, 30), (85, true, 30), (86, false, 210), (87, false, 255), (89, true, 30), (90, true, 315), (94, false, 230)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse1_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(686, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(686, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse1)
    (cert := [(1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (13, true, 2), (16, true, 2), (20, true, 2), (22, true, 2), (29, true, 2), (30, true, 2), (31, true, 11), (33, true, 2), (35, true, 2), (37, true, 7), (38, true, 2), (39, true, 4), (40, true, 2), (47, true, 2), (48, true, 2), (52, true, 2), (54, true, 2), (58, true, 2), (59, true, 2), (60, true, 4), (61, true, 1), (62, true, 1), (63, true, 2), (64, true, 4), (65, true, 2), (68, true, 2), (72, true, 2), (75, true, 2), (79, true, 2), (81, true, 1), (82, true, 2), (83, true, 2), (84, true, 2), (85, true, 2), (86, false, 4), (87, false, 7), (89, true, 2), (90, true, 11), (94, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse1_subset r hr


end ProofLab.Erdos1011N41
