import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse160

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf320 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse160)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (5, true, 2), (6, true, 13), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (14, true, 2), (15, true, 2), (17, true, 2), (23, true, 2), (25, true, 21), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 2), (31, true, 2), (33, true, 2), (34, true, 2), (35, true, 2), (36, true, 2), (37, true, 23), (38, true, 2), (40, true, 2), (41, true, 2), (45, true, 2), (47, true, 11), (51, true, 2), (53, true, 2), (58, true, 2), (59, true, 4), (65, true, 4), (66, true, 2), (70, true, 4), (71, true, 1), (72, true, 1), (75, true, 2), (78, true, 2), (81, true, 2), (82, true, 2), (83, true, 1), (85, true, 2), (86, true, 2), (87, true, 23), (88, true, 2), (89, true, 2), (90, false, 21), (92, true, 4), (93, true, 2), (95, true, 2), (96, true, 27), (98, true, 2), (99, true, 4), (100, false, 13)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse160_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf321 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse160)
    (cert := [(0, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (7, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 1), (15, true, 1), (16, true, 1), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (24, true, 2), (25, true, 38), (26, true, 2), (27, true, 1), (29, true, 1), (30, true, 2), (31, true, 2), (32, true, 20), (33, true, 1), (34, true, 1), (35, true, 1), (36, true, 2), (37, true, 40), (38, true, 2), (39, true, 2), (41, true, 2), (42, true, 2), (43, true, 2), (44, true, 2), (45, true, 4), (46, true, 18), (48, true, 2), (49, true, 19), (50, true, 1), (52, true, 1), (54, true, 2), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 4), (59, true, 2), (60, true, 1), (61, true, 2), (62, true, 1), (63, true, 1), (64, true, 1), (67, true, 1), (68, true, 1), (69, true, 1), (73, true, 2), (74, true, 2), (75, true, 4), (76, true, 2), (77, true, 2), (78, true, 4), (79, true, 2), (80, true, 4), (82, true, 4), (84, true, 1), (85, true, 2), (86, true, 2), (87, true, 40), (89, true, 2), (90, false, 38), (92, true, 3), (95, true, 1), (96, true, 44), (98, true, 22), (99, true, 2), (100, true, 20), (101, false, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse160_subset r hr


end ProofLab.Erdos1011N41
