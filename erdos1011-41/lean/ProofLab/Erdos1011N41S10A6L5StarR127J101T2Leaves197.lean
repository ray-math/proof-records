import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse197

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf394 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse197)
    (cert := [(0, true, 4), (4, true, 4), (5, true, 4), (6, true, 4), (7, true, 4), (8, true, 4), (9, true, 4), (10, true, 4), (11, true, 4), (13, true, 4), (14, true, 4), (15, true, 4), (17, true, 2), (18, true, 2), (20, true, 2), (21, true, 4), (23, true, 4), (25, true, 4), (27, true, 4), (31, true, 8), (33, true, 32), (36, true, 112), (37, true, 80), (40, true, 4), (42, true, 2), (43, true, 32), (44, true, 32), (45, true, 3), (47, true, 2), (48, true, 32), (49, true, 4), (50, true, 4), (51, true, 4), (52, true, 28), (53, true, 8), (54, true, 2), (56, true, 2), (57, true, 2), (59, true, 4), (60, true, 4), (61, true, 4), (62, true, 8), (63, true, 4), (64, true, 2), (66, true, 4), (67, true, 5), (68, true, 1), (71, true, 2), (73, true, 4), (74, true, 4), (75, true, 4), (76, true, 4), (77, true, 2), (78, true, 33), (79, true, 4), (80, true, 8), (81, true, 4), (82, true, 8), (83, true, 8), (85, true, 8), (89, true, 2), (90, true, 4), (91, true, 84), (92, true, 28), (93, true, 28), (94, true, 32), (95, true, 4), (96, true, 112), (97, false, 80), (99, true, 32), (100, false, 32), (101, false, 4), (102, false, 4), (103, false, 4), (104, false, 4), (105, true, 47), (108, true, 64), (109, false, 5), (111, true, 32)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse197_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf395 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse197)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 14), (5, true, 14), (8, true, 14), (11, true, 14), (12, true, 16), (13, true, 14), (14, true, 2), (15, true, 2), (16, true, 14), (18, true, 14), (19, true, 14), (22, true, 2), (24, true, 2), (26, true, 2), (28, true, 2), (29, true, 14), (30, true, 2), (32, true, 16), (33, true, 18), (34, true, 2), (35, true, 14), (37, true, 86), (38, true, 102), (39, true, 88), (40, true, 2), (41, true, 14), (43, true, 16), (45, true, 72), (46, true, 14), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 2), (53, true, 16), (54, true, 14), (55, true, 14), (58, true, 14), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 16), (64, true, 14), (65, true, 14), (66, true, 2), (67, true, 28), (69, true, 14), (70, true, 14), (72, true, 14), (74, true, 14), (78, true, 60), (79, true, 2), (80, true, 16), (81, true, 2), (82, true, 16), (83, true, 16), (84, true, 10), (86, true, 6), (87, true, 1), (88, true, 6), (91, true, 86), (92, true, 16), (93, true, 16), (94, true, 16), (95, true, 14), (97, false, 86), (98, true, 102), (99, true, 34), (100, false, 4), (101, false, 2), (102, false, 2), (103, false, 2), (104, false, 2), (105, true, 60), (106, false, 2), (107, true, 14), (108, true, 16), (109, false, 86), (110, true, 88)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse197_subset r hr


end ProofLab.Erdos1011N41
