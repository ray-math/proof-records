import ProofLab.Erdos1011N41S10A5L7R503J405T3Sparse13

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R503J405t3_leaf26 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3 ++ [⟨[(686, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3 ++ [⟨[(686, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R503J405t3_sparse13)
    (cert := [(0, true, 25), (1, true, 10), (3, true, 10), (5, true, 10), (6, true, 10), (7, true, 25), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 15), (15, true, 5), (16, true, 5), (17, true, 5), (28, true, 5), (29, true, 5), (36, true, 25), (37, true, 5), (38, true, 6), (39, true, 6), (40, true, 3), (41, true, 5), (42, true, 25), (43, true, 6), (44, true, 3), (45, true, 6), (46, true, 1), (47, true, 11), (49, true, 5), (51, true, 5), (52, true, 5), (53, true, 5), (54, true, 10), (59, true, 25), (61, true, 10), (74, true, 10), (85, true, 10), (86, true, 10), (88, true, 10), (89, true, 5), (90, true, 5), (99, true, 5), (101, true, 25), (102, true, 25), (103, true, 15), (105, true, 15), (106, true, 25), (107, true, 25), (108, true, 10), (112, true, 25), (114, true, 25), (115, true, 25)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R503J405t3_sparse13_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R503J405t3_leaf27 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3 ++ [⟨[(686, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3 ++ [⟨[(686, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R503J405t3_sparse13)
    (cert := [(0, true, 8), (2, true, 29), (4, true, 9), (7, true, 46), (9, true, 38), (11, true, 38), (13, true, 38), (15, true, 19), (16, true, 19), (17, true, 19), (18, true, 8), (19, true, 8), (20, true, 8), (21, true, 8), (22, true, 8), (23, true, 8), (24, true, 8), (25, true, 8), (26, true, 8), (27, true, 38), (30, true, 8), (31, true, 8), (32, true, 4), (33, true, 4), (34, true, 8), (35, true, 114), (37, true, 19), (38, true, 27), (39, true, 27), (40, true, 3), (41, true, 19), (43, true, 27), (44, true, 24), (45, true, 6), (47, true, 17), (48, true, 21), (49, true, 19), (50, true, 8), (51, true, 19), (52, true, 19), (53, true, 19), (54, true, 38), (55, true, 8), (56, true, 8), (57, true, 2), (58, true, 6), (60, true, 38), (62, true, 38), (63, true, 38), (64, true, 8), (65, true, 6), (66, true, 2), (67, true, 8), (68, true, 8), (69, true, 8), (70, true, 8), (71, true, 8), (72, true, 8), (73, true, 38), (75, true, 8), (76, true, 8), (77, true, 8), (78, true, 8), (79, true, 8), (80, true, 8), (81, true, 6), (82, true, 2), (83, true, 8), (84, true, 38), (86, true, 38), (87, true, 38), (89, true, 8), (90, true, 30), (91, true, 8), (92, true, 4), (93, true, 4), (94, true, 4), (95, true, 4), (96, true, 2), (97, true, 6), (98, true, 8), (99, true, 19), (100, true, 46), (101, true, 46), (102, true, 46), (103, true, 46), (104, true, 46), (105, true, 46), (106, true, 46), (107, true, 46), (108, true, 29), (109, true, 8), (113, true, 76), (114, false, 114)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R503J405t3_sparse13_subset r hr


end ProofLab.Erdos1011N41
