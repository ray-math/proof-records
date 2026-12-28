import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse208

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf416 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse208)
    (cert := [(0, true, 2), (3, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (9, true, 2), (11, true, 2), (13, true, 2), (14, true, 2), (15, true, 1), (19, true, 1), (21, true, 1), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 4), (31, true, 2), (32, true, 2), (33, true, 38), (36, true, 2), (38, true, 18), (39, true, 1), (41, true, 16), (42, true, 1), (44, true, 1), (46, true, 2), (47, true, 2), (48, true, 2), (49, true, 4), (52, true, 1), (53, true, 1), (55, true, 1), (57, true, 2), (58, true, 2), (59, true, 2), (60, true, 2), (61, true, 18), (62, true, 2), (63, true, 2), (64, true, 2), (65, true, 40), (66, true, 2), (68, true, 4), (69, true, 2), (70, true, 1), (72, true, 2), (73, true, 1), (74, true, 2), (77, true, 1), (78, true, 2), (81, true, 2), (82, true, 2), (83, true, 4), (85, true, 2), (86, true, 2), (87, true, 4), (89, true, 2), (90, true, 4), (92, true, 4), (97, true, 1), (98, true, 2), (99, true, 40), (100, true, 2), (102, true, 2), (105, false, 38), (108, false, 2), (109, true, 66), (111, true, 4), (112, false, 16), (115, true, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse208_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf417 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse208)
    (cert := [(1, true, 5), (2, true, 5), (4, true, 5), (5, true, 5), (8, true, 5), (9, true, 5), (10, true, 5), (12, true, 3), (15, true, 5), (16, true, 2), (17, true, 1), (18, true, 5), (20, true, 3), (21, true, 5), (22, true, 2), (23, true, 1), (28, true, 5), (29, true, 3), (30, true, 5), (33, true, 3), (34, true, 5), (35, true, 2), (37, true, 121), (40, true, 8), (43, true, 8), (45, true, 8), (50, true, 8), (51, true, 3), (52, true, 5), (53, true, 5), (54, true, 3), (55, true, 3), (56, true, 5), (60, true, 5), (61, true, 5), (62, true, 5), (64, true, 5), (65, true, 8), (66, true, 5), (67, true, 5), (68, true, 3), (71, true, 16), (75, true, 16), (76, true, 8), (79, true, 16), (80, true, 8), (84, true, 8), (88, true, 8), (91, true, 8), (93, true, 5), (94, true, 2), (95, true, 1), (96, true, 4), (99, true, 8), (100, true, 5), (101, true, 5), (102, true, 5), (103, true, 5), (105, false, 3), (107, true, 5), (109, true, 33), (113, true, 7), (116, false, 121)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse208_subset r hr


end ProofLab.Erdos1011N41
