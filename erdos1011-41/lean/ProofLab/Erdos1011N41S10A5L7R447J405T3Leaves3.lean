import ProofLab.Erdos1011N41S10A5L7R447J405T3Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R447J405t3_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 3 ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 3 ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R447J405t3_sparse3)
    (cert := [(0, true, 145), (1, true, 60), (2, true, 145), (3, true, 120), (4, true, 145), (5, true, 24), (6, true, 120), (7, true, 120), (9, true, 20), (10, true, 26), (11, true, 25), (12, true, 65), (13, true, 60), (14, true, 25), (15, true, 25), (16, true, 25), (18, true, 25), (19, true, 25), (21, true, 25), (22, true, 25), (23, true, 20), (24, true, 5), (25, true, 96), (26, true, 25), (27, true, 25), (28, true, 10), (29, true, 15), (30, true, 20), (31, true, 5), (33, true, 100), (34, true, 94), (35, true, 96), (36, true, 324), (38, true, 60), (39, true, 60), (40, true, 60), (41, true, 25), (42, true, 25), (43, true, 25), (44, true, 25), (45, true, 85), (46, true, 95), (47, true, 85), (48, true, 85), (49, true, 10), (50, true, 80), (51, true, 40), (52, true, 96), (54, true, 25), (55, true, 25), (56, true, 25), (57, true, 25), (60, true, 25), (61, true, 25), (62, true, 25), (63, true, 25), (64, true, 24), (65, true, 72), (66, true, 96), (68, true, 25), (70, true, 25), (71, true, 25), (72, true, 21), (73, true, 4), (74, true, 10), (75, true, 15), (76, true, 25), (77, true, 10), (78, true, 15), (80, true, 25), (82, true, 96), (83, true, 96), (85, true, 96), (87, true, 96), (88, true, 25), (89, true, 25), (90, true, 25), (92, true, 25), (93, true, 25), (94, true, 24), (95, true, 48), (96, true, 24), (98, true, 96), (99, true, 36), (100, true, 24), (102, true, 49), (103, true, 145), (104, true, 145), (105, true, 145), (106, true, 145), (107, true, 145), (108, true, 145), (109, true, 145), (110, true, 120), (111, true, 25), (112, true, 5), (116, false, 5), (117, true, 194), (118, false, 324)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R447J405t3_sparse3_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R447J405t3_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 3 ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 3 ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R447J405t3_sparse3)
    (cert := [(0, true, 423), (2, true, 423), (3, true, 342), (4, true, 423), (6, true, 342), (7, true, 342), (8, true, 171), (11, true, 81), (12, true, 234), (13, true, 171), (14, true, 81), (15, true, 81), (16, true, 27), (17, true, 54), (18, true, 81), (19, true, 36), (20, true, 45), (21, true, 81), (22, true, 81), (23, true, 63), (24, true, 18), (25, true, 133), (26, true, 81), (27, true, 81), (28, true, 72), (29, true, 9), (30, true, 72), (31, true, 9), (32, true, 209), (33, true, 342), (34, true, 342), (35, true, 133), (37, true, 342), (38, true, 171), (39, true, 171), (40, true, 171), (41, true, 81), (42, true, 81), (43, true, 81), (44, true, 81), (45, true, 252), (46, true, 261), (47, true, 252), (48, true, 252), (49, true, 9), (50, true, 189), (51, true, 153), (53, true, 133), (54, true, 81), (55, true, 81), (56, true, 81), (57, true, 81), (58, true, 18), (59, true, 18), (60, true, 45), (61, true, 81), (62, true, 81), (63, true, 81), (65, true, 133), (67, true, 133), (68, true, 81), (69, true, 81), (71, true, 81), (72, true, 81), (74, true, 81), (76, true, 81), (79, true, 81), (80, true, 81), (81, true, 95), (82, true, 38), (84, true, 133), (86, true, 133), (87, true, 133), (88, true, 81), (89, true, 81), (90, true, 27), (91, true, 54), (92, true, 81), (93, true, 81), (94, true, 114), (95, true, 19), (97, true, 57), (98, true, 76), (100, true, 133), (101, true, 38), (102, true, 290), (103, true, 423), (104, true, 423), (105, true, 423), (106, true, 423), (107, true, 423), (108, true, 423), (109, true, 423), (110, true, 342), (111, true, 81), (112, true, 63), (116, false, 63), (117, true, 893), (118, true, 342)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R447J405t3_sparse3_subset r hr


end ProofLab.Erdos1011N41
