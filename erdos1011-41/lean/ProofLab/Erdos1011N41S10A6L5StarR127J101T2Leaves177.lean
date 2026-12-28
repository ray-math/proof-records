import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse177

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf354 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse177)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (13, true, 2), (14, true, 2), (16, true, 1), (17, true, 1), (19, true, 1), (20, true, 2), (23, true, 2), (24, true, 2), (26, true, 2), (29, true, 4), (31, true, 14), (32, true, 38), (33, true, 24), (34, true, 40), (36, true, 2), (37, true, 1), (38, true, 2), (40, true, 1), (41, true, 1), (43, true, 2), (44, true, 2), (45, true, 2), (46, true, 2), (47, true, 4), (49, true, 1), (50, true, 8), (53, true, 1), (55, true, 1), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 2), (60, true, 4), (61, true, 3), (62, true, 2), (63, true, 2), (64, true, 1), (68, true, 3), (69, true, 2), (70, true, 2), (71, true, 1), (72, true, 1), (73, true, 1), (74, true, 2), (75, true, 2), (76, true, 2), (77, true, 3), (78, true, 2), (79, true, 2), (80, true, 4), (81, true, 2), (82, true, 2), (84, true, 4), (85, true, 2), (86, true, 4), (87, true, 4), (90, true, 1), (92, true, 38), (93, true, 16), (94, true, 2), (95, true, 2), (96, true, 2), (98, false, 38), (99, true, 64), (100, false, 14), (101, true, 16), (103, true, 2), (105, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse177_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf355 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse177)
    (cert := [(0, true, 14), (3, true, 14), (4, true, 14), (5, true, 14), (6, true, 14), (7, true, 14), (8, true, 14), (9, true, 14), (10, true, 10), (11, true, 14), (12, true, 2), (13, true, 2), (14, true, 4), (15, true, 14), (18, true, 14), (19, true, 14), (21, true, 4), (22, true, 4), (25, true, 4), (27, true, 4), (28, true, 8), (30, true, 10), (31, true, 44), (32, true, 116), (34, true, 130), (35, true, 70), (36, true, 4), (37, true, 14), (38, true, 14), (39, true, 58), (40, true, 14), (42, true, 14), (43, true, 4), (44, true, 4), (45, true, 4), (46, true, 4), (47, true, 18), (48, true, 14), (51, true, 14), (52, true, 56), (54, true, 14), (56, true, 4), (57, true, 4), (58, true, 4), (59, true, 4), (60, true, 18), (61, true, 28), (62, true, 4), (63, true, 28), (65, true, 14), (66, true, 14), (67, true, 14), (69, true, 14), (77, true, 42), (78, true, 4), (79, true, 4), (80, true, 18), (81, true, 4), (83, true, 4), (84, true, 18), (85, true, 4), (86, true, 18), (87, true, 18), (88, true, 4), (89, true, 3), (91, true, 14), (92, true, 116), (93, true, 44), (94, true, 14), (95, true, 14), (96, true, 14), (98, false, 116), (99, true, 130), (100, false, 44), (101, true, 42), (102, true, 70), (103, true, 72), (105, true, 14), (106, false, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse177_subset r hr


end ProofLab.Erdos1011N41
