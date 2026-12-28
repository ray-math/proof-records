import ProofLab.Erdos1011N41S10A5L9R471J85T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R471J85t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 3 ++ [⟨[(685, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 3 ++ [⟨[(685, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R471J85t3_sparse0)
    (cert := [(0, true, 18), (1, true, 12), (4, true, 6), (5, true, 12), (7, true, 6), (8, true, 18), (9, true, 24), (11, true, 12), (12, true, 12), (14, true, 18), (15, true, 24), (16, true, 36), (17, true, 6), (18, true, 8), (19, true, 6), (22, true, 6), (24, true, 24), (25, true, 24), (26, true, 6), (28, true, 6), (29, true, 6), (33, true, 6), (34, true, 8), (38, true, 8), (42, true, 390), (45, true, 6), (47, true, 8), (48, true, 6), (50, true, 60), (52, true, 8), (54, true, 60), (57, true, 18), (58, true, 18), (59, true, 18), (60, true, 24), (61, true, 8), (62, true, 16), (64, true, 14), (66, true, 6), (68, true, 60), (71, true, 60), (75, true, 18), (76, true, 18), (77, true, 18), (78, true, 114), (83, true, 6), (84, true, 8), (88, true, 6), (91, true, 6), (93, true, 8), (96, true, 6), (98, true, 24), (99, true, 4), (100, true, 2), (101, true, 24), (102, true, 8), (104, true, 8), (107, true, 8), (109, true, 18), (111, true, 2), (112, true, 24), (113, true, 18), (117, true, 8), (118, true, 19), (120, true, 18), (122, true, 18), (124, true, 6), (125, false, 60), (126, false, 390)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R471J85t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 3 ++ [⟨[(685, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 3 ++ [⟨[(685, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R471J85t3_sparse0)
    (cert := [(0, true, 28), (2, true, 7), (3, true, 79), (4, true, 49), (5, true, 133), (6, true, 35), (7, true, 14), (8, true, 105), (9, true, 161), (10, true, 91), (11, true, 14), (13, true, 161), (14, true, 133), (15, true, 147), (16, true, 147), (18, true, 71), (20, true, 14), (21, true, 133), (23, true, 161), (27, true, 14), (30, true, 14), (31, true, 14), (32, true, 14), (34, true, 71), (35, true, 14), (36, true, 14), (37, true, 71), (39, true, 14), (40, true, 14), (41, true, 14), (43, true, 147), (44, true, 1470), (46, true, 68), (47, true, 3), (49, true, 14), (51, true, 294), (52, true, 41), (53, true, 30), (55, true, 147), (56, true, 147), (57, true, 147), (58, true, 147), (62, true, 114), (63, true, 90), (65, true, 161), (67, true, 14), (69, true, 294), (70, true, 14), (72, true, 147), (73, true, 147), (74, true, 14), (75, true, 294), (79, true, 588), (80, true, 14), (81, true, 14), (82, true, 14), (84, true, 71), (85, true, 14), (86, true, 14), (87, true, 14), (89, true, 14), (90, true, 14), (92, true, 14), (93, true, 71), (94, true, 14), (95, true, 14), (97, true, 14), (99, true, 76), (100, true, 137), (101, true, 147), (102, true, 5), (103, true, 14), (105, true, 71), (106, true, 14), (108, true, 71), (109, true, 161), (110, true, 24), (111, true, 161), (113, true, 19), (114, true, 14), (115, true, 14), (116, true, 14), (117, true, 71), (118, true, 76), (119, true, 161), (121, true, 70), (122, true, 147), (123, true, 14), (125, false, 294), (126, true, 147), (127, false, 1470)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_subset r hr


end ProofLab.Erdos1011N41
