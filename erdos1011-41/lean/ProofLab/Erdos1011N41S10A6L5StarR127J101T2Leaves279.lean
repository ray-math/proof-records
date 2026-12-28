import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse279

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf558 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse279)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (8, true, 2), (9, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (15, true, 2), (17, true, 2), (19, true, 2), (20, true, 2), (22, true, 2), (24, true, 2), (27, true, 4), (28, true, 8), (30, true, 2), (31, true, 40), (34, true, 38), (35, true, 2), (37, true, 22), (38, true, 2), (39, true, 22), (41, true, 2), (42, true, 2), (43, true, 6), (44, true, 20), (45, true, 2), (46, true, 2), (47, true, 2), (48, true, 2), (49, true, 4), (51, true, 2), (52, true, 2), (54, true, 2), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 4), (60, true, 2), (62, true, 2), (63, true, 2), (65, true, 2), (66, true, 2), (67, true, 2), (69, true, 4), (71, true, 2), (72, true, 2), (73, true, 2), (74, true, 4), (75, true, 2), (77, true, 2), (78, true, 4), (80, true, 4), (81, true, 4), (82, true, 1), (84, true, 2), (85, true, 2), (86, true, 40), (87, true, 2), (89, true, 42), (90, false, 38), (91, true, 2), (92, false, 8), (93, true, 22), (95, false, 2), (96, false, 20), (97, true, 8), (99, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse279_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf559 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse279)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (3, true, 6), (5, true, 6), (6, true, 6), (7, true, 6), (8, true, 6), (9, true, 6), (10, true, 2), (12, true, 2), (14, true, 6), (16, true, 6), (17, true, 6), (18, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (25, true, 2), (26, true, 6), (28, true, 18), (29, true, 18), (30, true, 6), (31, true, 60), (32, true, 6), (33, true, 6), (34, true, 54), (36, true, 6), (38, true, 2), (40, true, 6), (42, true, 6), (43, true, 12), (44, true, 12), (45, true, 2), (46, true, 2), (47, true, 2), (48, true, 2), (49, true, 8), (50, true, 6), (53, true, 6), (54, true, 6), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 8), (61, true, 12), (63, true, 2), (64, true, 6), (66, true, 6), (68, true, 6), (69, true, 12), (70, true, 6), (72, true, 2), (73, true, 2), (74, true, 8), (76, true, 2), (77, true, 2), (78, true, 8), (79, true, 2), (80, true, 6), (81, true, 8), (82, true, 1), (83, true, 2), (84, true, 6), (85, true, 6), (86, true, 60), (87, true, 6), (89, true, 66), (90, false, 54), (91, true, 6), (92, false, 18), (95, false, 2), (96, false, 12), (97, true, 36), (98, true, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse279_subset r hr


end ProofLab.Erdos1011N41
