import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse98

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf196 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse98)
    (cert := [(0, true, 26), (1, true, 26), (2, true, 26), (3, true, 26), (4, true, 24), (7, true, 26), (8, true, 26), (9, true, 2), (10, true, 26), (11, true, 26), (12, true, 26), (13, true, 26), (14, true, 26), (15, true, 26), (17, true, 2), (18, true, 2), (20, true, 26), (22, true, 26), (24, true, 26), (26, true, 2), (29, true, 2), (31, true, 2), (32, true, 2), (34, true, 6), (35, true, 22), (37, true, 26), (38, true, 26), (39, true, 26), (40, true, 184), (41, true, 2), (42, true, 26), (43, true, 24), (44, true, 2), (45, true, 26), (47, true, 104), (53, true, 2), (54, true, 2), (55, true, 2), (56, true, 2), (57, true, 28), (59, true, 26), (60, true, 24), (61, true, 2), (62, true, 26), (63, true, 130), (64, true, 26), (65, true, 104), (66, true, 130), (67, true, 26), (69, true, 2), (70, true, 2), (71, true, 2), (72, true, 2), (73, true, 28), (74, true, 28), (77, true, 24), (80, true, 2), (83, true, 52), (84, true, 26), (85, true, 52), (88, true, 26), (89, true, 2), (90, true, 2), (92, true, 16), (94, true, 12), (95, true, 2), (96, true, 2), (97, true, 28), (98, true, 2), (99, true, 28), (100, true, 1), (101, true, 12), (104, true, 26), (105, true, 26), (106, true, 26), (107, true, 26), (108, false, 28), (110, true, 78), (111, false, 184), (113, false, 104), (114, true, 416)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse98_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf197 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse98)
    (cert := [(0, true, 26), (2, true, 26), (3, true, 26), (5, true, 26), (6, true, 26), (8, true, 26), (10, true, 26), (11, true, 26), (12, true, 26), (13, true, 26), (16, true, 6), (17, true, 2), (19, true, 8), (21, true, 13), (23, true, 13), (25, true, 13), (27, true, 8), (28, true, 8), (30, true, 8), (33, true, 8), (35, true, 24), (36, true, 10), (37, true, 26), (38, true, 26), (39, true, 26), (40, true, 242), (41, true, 8), (42, true, 13), (43, true, 13), (46, true, 13), (48, true, 26), (49, true, 13), (50, true, 26), (51, true, 13), (52, true, 26), (53, true, 8), (54, true, 8), (55, true, 8), (56, true, 8), (57, true, 34), (58, true, 13), (61, true, 13), (62, true, 13), (68, true, 8), (70, true, 8), (71, true, 8), (72, true, 8), (73, true, 34), (74, true, 13), (75, true, 13), (76, true, 13), (78, true, 2), (79, true, 6), (81, true, 26), (82, true, 13), (86, true, 13), (87, true, 26), (89, true, 8), (90, true, 8), (91, true, 10), (93, true, 14), (94, true, 10), (95, true, 8), (96, true, 8), (97, true, 34), (98, true, 8), (99, true, 34), (102, true, 4), (103, true, 9), (104, true, 26), (105, true, 26), (106, true, 26), (108, false, 34), (110, true, 78), (111, false, 242), (113, true, 104)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse98_subset r hr


end ProofLab.Erdos1011N41
