import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse78

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf156 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(724, (1 : Int))], some (1 : Int), none⟩, ⟨[(728, (1 : Int))], some (1 : Int), none⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(724, (1 : Int))], some (1 : Int), none⟩, ⟨[(728, (1 : Int))], some (1 : Int), none⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse78)
    (cert := [(1, true, 12), (3, true, 12), (4, true, 8), (5, true, 12), (6, true, 12), (8, true, 12), (9, true, 12), (10, true, 12), (11, true, 12), (12, true, 10), (14, true, 262), (16, true, 12), (17, true, 12), (22, true, 12), (23, true, 2), (24, true, 8), (25, true, 12), (26, true, 10), (27, true, 12), (28, true, 6), (29, true, 4), (36, true, 4), (37, true, 6), (38, true, 12), (40, true, 12), (41, true, 262), (44, true, 362), (48, true, 22), (49, true, 22), (50, true, 22), (51, true, 250), (57, true, 22), (58, true, 10), (59, true, 12), (60, true, 2), (61, true, 12), (62, true, 8), (63, true, 6), (64, true, 12), (65, true, 4), (71, true, 22), (73, true, 44), (75, true, 44), (76, true, 22), (77, true, 44), (78, true, 12), (79, true, 10), (82, true, 12), (83, true, 4), (84, true, 6), (88, true, 22), (91, true, 22), (94, true, 11), (96, true, 12), (97, true, 12), (99, true, 12), (100, true, 12), (101, false, 22), (102, true, 274), (104, false, 250), (113, false, 362)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse78_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf157 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(724, (1 : Int))], some (1 : Int), none⟩, ⟨[(728, (1 : Int))], some (1 : Int), none⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(724, (1 : Int))], some (1 : Int), none⟩, ⟨[(728, (1 : Int))], some (1 : Int), none⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse78)
    (cert := [(0, true, 412), (1, true, 26), (2, true, 26), (3, true, 26), (5, true, 26), (7, true, 26), (8, true, 26), (9, true, 26), (10, true, 26), (13, true, 26), (15, true, 26), (18, true, 4), (19, true, 18), (20, true, 18), (21, true, 4), (24, true, 26), (25, true, 26), (27, true, 26), (30, true, 12), (31, true, 10), (32, true, 14), (33, true, 8), (34, true, 22), (35, true, 22), (39, true, 48), (40, true, 438), (41, true, 672), (42, true, 412), (43, true, 52), (45, true, 52), (46, true, 26), (47, true, 22), (48, true, 26), (49, true, 26), (50, true, 26), (51, true, 234), (52, true, 22), (53, true, 22), (54, true, 22), (55, true, 22), (56, true, 48), (58, true, 26), (60, true, 26), (61, true, 26), (62, true, 26), (63, true, 26), (66, true, 22), (67, true, 22), (68, true, 22), (69, true, 22), (70, true, 48), (72, true, 26), (73, true, 26), (74, true, 22), (75, true, 52), (76, true, 26), (77, true, 52), (79, true, 26), (80, true, 22), (81, true, 22), (83, true, 48), (85, true, 22), (86, true, 22), (87, true, 48), (89, true, 22), (90, true, 48), (92, true, 9), (93, true, 4), (95, true, 412), (96, true, 26), (97, true, 438), (98, true, 26), (99, true, 26), (100, true, 26), (101, false, 48), (102, true, 1110), (103, false, 412), (104, false, 234), (106, true, 52), (108, false, 26), (112, true, 52), (113, true, 52)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse78_subset r hr


end ProofLab.Erdos1011N41
