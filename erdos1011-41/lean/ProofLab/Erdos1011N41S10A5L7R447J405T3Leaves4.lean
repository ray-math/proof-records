import ProofLab.Erdos1011N41S10A5L7R447J405T3Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R447J405t3_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 3 ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 3 ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R447J405t3_sparse4)
    (cert := [(1, true, 4), (3, true, 4), (4, true, 4), (7, true, 4), (8, true, 4), (9, true, 4), (10, true, 4), (11, true, 4), (12, true, 4), (13, true, 4), (14, true, 4), (15, true, 2), (16, true, 4), (17, true, 4), (19, true, 2), (20, true, 2), (31, true, 3), (38, true, 12), (39, true, 12), (40, true, 12), (43, true, 3), (45, true, 2), (46, true, 2), (47, true, 2), (52, true, 2), (53, true, 2), (54, true, 2), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 4), (62, true, 3), (71, true, 3), (74, true, 1), (75, true, 2), (87, true, 3), (89, true, 3), (91, true, 3), (92, true, 2), (93, true, 1), (99, true, 3), (103, true, 2), (104, true, 1), (105, true, 1), (106, true, 1), (107, true, 4), (109, true, 4), (110, true, 16), (111, true, 5), (113, true, 4), (114, true, 16), (119, true, 24), (121, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R447J405t3_sparse4_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R447J405t3_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 3 ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 3 ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R447J405t3_sparse4)
    (cert := [(0, true, 145), (2, true, 5), (5, true, 60), (6, true, 145), (8, true, 120), (9, true, 145), (11, true, 24), (12, true, 120), (14, true, 120), (16, true, 20), (17, true, 26), (18, true, 25), (19, true, 60), (20, true, 60), (21, true, 25), (22, true, 25), (23, true, 25), (24, true, 25), (25, true, 25), (26, true, 25), (27, true, 25), (28, true, 20), (29, true, 5), (30, true, 96), (32, true, 25), (33, true, 25), (34, true, 10), (35, true, 15), (36, true, 20), (37, true, 5), (41, true, 100), (42, true, 94), (43, true, 96), (44, true, 329), (45, true, 60), (46, true, 60), (47, true, 60), (48, true, 25), (49, true, 25), (50, true, 25), (51, true, 25), (53, true, 80), (54, true, 100), (55, true, 85), (56, true, 85), (57, true, 10), (59, true, 85), (60, true, 35), (61, true, 96), (63, true, 25), (64, true, 25), (65, true, 25), (66, true, 25), (67, true, 25), (68, true, 25), (69, true, 25), (70, true, 25), (72, true, 24), (73, true, 72), (74, true, 96), (76, true, 25), (77, true, 25), (78, true, 25), (79, true, 21), (80, true, 4), (81, true, 10), (82, true, 15), (83, true, 25), (84, true, 10), (85, true, 15), (86, true, 25), (88, true, 96), (89, true, 96), (90, true, 96), (92, true, 96), (94, true, 25), (95, true, 25), (96, true, 25), (97, true, 25), (98, true, 25), (100, true, 24), (101, true, 48), (102, true, 24), (104, true, 96), (105, true, 36), (106, true, 24), (107, true, 49), (108, true, 145), (109, true, 145), (110, true, 145), (111, true, 145), (112, true, 145), (113, true, 145), (114, true, 145), (115, true, 120), (116, true, 25), (121, true, 194), (122, false, 329)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R447J405t3_sparse4_subset r hr


end ProofLab.Erdos1011N41
