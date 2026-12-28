import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse283

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf566 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse283)
    (cert := [(0, true, 4), (2, true, 4), (3, true, 4), (4, true, 4), (5, true, 4), (6, true, 4), (8, true, 4), (10, true, 4), (11, true, 4), (12, true, 4), (14, true, 4), (15, true, 4), (16, true, 2), (17, true, 2), (19, true, 2), (21, true, 4), (23, true, 4), (25, true, 4), (27, true, 4), (29, true, 8), (30, true, 4), (31, true, 4), (32, true, 4), (33, true, 128), (34, true, 80), (35, true, 4), (36, true, 4), (37, true, 4), (38, true, 49), (40, true, 2), (41, true, 2), (43, true, 1), (44, true, 4), (45, true, 44), (49, true, 4), (51, true, 4), (52, true, 4), (53, true, 8), (54, true, 2), (56, true, 2), (58, true, 2), (59, true, 4), (60, true, 4), (61, true, 4), (62, true, 4), (63, true, 8), (64, true, 2), (67, true, 4), (68, true, 4), (69, true, 2), (70, true, 4), (73, true, 1), (74, true, 2), (75, true, 3), (77, true, 4), (78, true, 4), (79, true, 8), (81, true, 4), (82, true, 4), (83, true, 8), (85, true, 8), (86, true, 8), (88, true, 2), (89, true, 4), (91, true, 4), (92, true, 84), (93, true, 4), (95, true, 132), (96, false, 80), (97, true, 4), (98, false, 3), (99, true, 4), (100, true, 8), (101, false, 4), (102, false, 44), (103, true, 49)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse283_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf567 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1012, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1012, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse283)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (4, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (11, true, 2), (13, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (20, true, 2), (22, true, 2), (24, true, 2), (26, true, 2), (28, true, 4), (30, true, 2), (32, true, 22), (34, true, 38), (35, true, 2), (36, true, 2), (37, true, 2), (39, true, 20), (40, true, 2), (42, true, 2), (44, true, 2), (46, true, 2), (47, true, 40), (48, true, 16), (49, true, 2), (50, true, 2), (52, true, 2), (53, true, 4), (55, true, 2), (57, true, 2), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 2), (63, true, 4), (65, true, 2), (66, true, 2), (68, true, 2), (69, true, 2), (71, true, 2), (72, true, 2), (76, true, 2), (77, true, 2), (78, true, 2), (79, true, 4), (80, true, 2), (82, true, 2), (83, true, 4), (84, true, 4), (86, true, 4), (87, true, 1), (90, true, 2), (91, true, 2), (92, true, 40), (93, true, 2), (95, true, 22), (96, false, 38), (97, true, 2), (98, false, 2), (99, true, 2), (100, true, 2), (101, false, 2), (102, true, 58), (104, false, 2), (106, false, 4), (107, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse283_subset r hr


end ProofLab.Erdos1011N41
