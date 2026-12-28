import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse9

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse9)
    (cert := [(0, true, 9), (2, true, 9), (3, true, 9), (5, true, 9), (8, true, 9), (9, true, 9), (10, true, 9), (11, true, 9), (13, true, 10), (14, true, 8), (17, true, 4), (19, true, 14), (20, true, 9), (21, true, 9), (26, true, 18), (30, true, 72), (31, true, 4), (32, true, 14), (34, true, 4), (35, true, 14), (37, true, 72), (38, true, 18), (44, true, 9), (45, true, 9), (46, true, 63), (49, true, 6), (50, true, 12), (51, true, 9), (52, true, 9), (57, true, 14), (58, true, 22), (61, true, 18), (66, true, 18), (67, true, 6), (70, true, 5), (71, true, 25), (72, true, 5), (74, true, 14), (76, true, 9), (77, true, 18), (78, true, 36), (79, true, 9), (80, true, 9), (83, true, 18), (86, true, 9), (87, true, 9), (90, true, 18), (92, true, 9), (93, true, 9), (96, true, 9), (98, true, 9), (99, true, 9), (100, true, 9), (103, false, 72), (105, false, 63), (106, true, 18), (107, true, 72)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse9_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse9)
    (cert := [(0, true, 30), (1, true, 30), (4, true, 30), (6, true, 30), (7, true, 30), (8, true, 30), (9, true, 30), (10, true, 30), (11, true, 30), (12, true, 3), (15, true, 60), (16, true, 3), (18, true, 10), (19, true, 50), (20, true, 30), (21, true, 30), (22, true, 3), (23, true, 3), (24, true, 3), (25, true, 3), (27, true, 12), (28, true, 27), (29, true, 24), (32, true, 60), (33, true, 3), (35, true, 40), (36, true, 20), (37, true, 240), (38, true, 60), (39, true, 255), (40, true, 3), (41, true, 3), (42, true, 3), (43, true, 3), (45, true, 63), (47, true, 30), (48, true, 30), (50, true, 60), (53, true, 3), (54, true, 3), (55, true, 50), (56, true, 70), (59, true, 3), (60, true, 3), (62, true, 15), (63, true, 27), (64, true, 21), (65, true, 50), (66, true, 10), (67, true, 70), (68, true, 30), (69, true, 20), (72, true, 40), (73, true, 20), (74, true, 70), (75, true, 10), (77, true, 60), (78, true, 120), (79, true, 30), (80, true, 30), (81, true, 3), (82, true, 3), (84, true, 63), (85, true, 3), (86, true, 21), (87, true, 30), (88, true, 12), (89, true, 3), (91, true, 63), (94, true, 63), (95, true, 3), (96, true, 27), (97, true, 27), (99, true, 30), (103, false, 240), (105, true, 60), (106, false, 255)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse9_subset r hr


end ProofLab.Erdos1011N41
