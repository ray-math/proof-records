import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse35

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf70 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35)
    (cert := [(0, true, 26), (1, true, 26), (2, true, 26), (3, true, 26), (6, true, 26), (7, true, 26), (8, true, 26), (9, true, 2), (10, true, 26), (12, true, 24), (14, true, 8), (15, true, 8), (17, true, 13), (18, true, 13), (20, true, 13), (21, true, 8), (23, true, 8), (24, true, 8), (25, true, 8), (27, true, 14), (28, true, 18), (29, true, 2), (33, true, 26), (34, true, 26), (35, true, 250), (36, true, 26), (37, true, 224), (40, true, 13), (41, true, 8), (44, true, 13), (45, true, 13), (46, true, 26), (47, true, 52), (48, true, 26), (49, true, 8), (52, true, 8), (53, true, 8), (55, true, 8), (57, true, 34), (59, true, 13), (60, true, 13), (62, true, 13), (63, true, 8), (66, true, 8), (67, true, 8), (68, true, 8), (70, true, 34), (72, true, 26), (73, true, 13), (77, true, 8), (78, true, 13), (79, true, 13), (81, true, 13), (84, true, 26), (85, true, 13), (86, true, 8), (88, true, 8), (90, true, 34), (92, true, 8), (95, true, 8), (99, true, 34), (100, true, 8), (101, true, 10), (102, true, 12), (103, true, 12), (104, true, 34), (106, true, 8), (107, true, 5), (108, true, 26), (109, true, 26), (110, true, 26), (111, true, 250), (112, true, 26), (116, false, 26), (118, true, 276), (119, true, 13), (120, false, 224), (121, true, 91), (122, true, 26)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf71 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35)
    (cert := [(0, true, 26), (1, true, 26), (2, true, 26), (4, true, 26), (5, true, 26), (6, true, 26), (7, true, 26), (11, true, 26), (12, true, 26), (13, true, 26), (14, true, 8), (16, true, 8), (17, true, 13), (18, true, 13), (19, true, 13), (21, true, 8), (22, true, 8), (24, true, 8), (26, true, 8), (29, true, 14), (30, true, 10), (31, true, 10), (32, true, 328), (34, true, 26), (35, true, 26), (38, true, 354), (39, true, 26), (40, true, 26), (42, true, 8), (43, true, 13), (45, true, 13), (46, true, 13), (50, true, 8), (51, true, 8), (54, true, 8), (56, true, 8), (58, true, 34), (59, true, 13), (61, true, 13), (62, true, 13), (64, true, 8), (65, true, 8), (67, true, 8), (69, true, 8), (71, true, 34), (72, true, 13), (74, true, 13), (75, true, 13), (76, true, 8), (78, true, 26), (80, true, 13), (82, true, 13), (83, true, 26), (87, true, 8), (89, true, 8), (91, true, 34), (92, true, 6), (93, true, 2), (94, true, 8), (96, true, 12), (97, true, 10), (98, true, 12), (100, true, 8), (103, true, 34), (105, true, 34), (106, true, 8), (107, true, 5), (108, true, 26), (109, true, 26), (110, true, 354), (111, true, 26), (112, true, 26), (113, false, 328), (118, true, 52), (119, true, 52), (120, true, 354)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_subset r hr


end ProofLab.Erdos1011N41
