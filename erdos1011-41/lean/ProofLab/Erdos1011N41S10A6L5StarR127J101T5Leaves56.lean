import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse56

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf112 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse56)
    (cert := [(0, true, 26), (2, true, 26), (3, true, 26), (5, true, 26), (6, true, 26), (7, true, 26), (8, true, 26), (10, true, 26), (12, true, 26), (13, true, 26), (14, true, 8), (15, true, 8), (16, true, 13), (18, true, 13), (19, true, 13), (20, true, 2), (21, true, 6), (22, true, 8), (23, true, 8), (24, true, 8), (25, true, 10), (26, true, 4), (27, true, 2), (28, true, 18), (29, true, 26), (30, true, 26), (31, true, 26), (32, true, 26), (33, true, 26), (34, true, 328), (38, true, 8), (39, true, 13), (40, true, 13), (42, true, 13), (44, true, 8), (45, true, 8), (46, true, 8), (47, true, 8), (49, true, 34), (50, true, 13), (52, true, 13), (54, true, 13), (55, true, 8), (56, true, 8), (57, true, 8), (58, true, 8), (60, true, 34), (61, true, 13), (62, true, 13), (63, true, 13), (64, true, 8), (65, true, 13), (67, true, 26), (69, true, 26), (70, true, 13), (73, true, 8), (74, true, 8), (75, true, 26), (76, true, 8), (78, true, 8), (79, true, 8), (81, true, 34), (82, true, 8), (84, true, 34), (86, true, 34), (88, true, 8), (89, true, 5), (90, true, 26), (91, true, 26), (92, true, 26), (93, true, 26), (94, true, 26), (97, true, 52), (98, true, 78), (99, false, 328)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse56_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf113 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(774, (1 : Int))], some (1 : Int), none⟩, ⟨[(782, (1 : Int))], some (1 : Int), none⟩, ⟨[(902, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(774, (1 : Int))], some (1 : Int), none⟩, ⟨[(782, (1 : Int))], some (1 : Int), none⟩, ⟨[(902, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse56)
    (cert := [(1, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (7, true, 2), (8, true, 8), (9, true, 2), (11, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (26, true, 2), (29, true, 2), (30, true, 2), (31, true, 8), (32, true, 2), (33, true, 8), (35, true, 14), (36, true, 6), (37, true, 6), (39, true, 2), (41, true, 2), (42, true, 2), (43, true, 6), (48, true, 2), (51, true, 2), (53, true, 2), (54, true, 2), (59, true, 2), (61, true, 2), (62, true, 2), (66, true, 4), (68, true, 2), (71, true, 4), (72, true, 2), (77, true, 2), (80, true, 2), (83, true, 2), (85, true, 2), (87, true, 1), (90, true, 2), (91, true, 2), (92, true, 2), (94, true, 2), (95, true, 2), (97, true, 10), (98, true, 12), (99, true, 14), (100, false, 6), (102, false, 6), (108, false, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse56_subset r hr


end ProofLab.Erdos1011N41
