import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse168

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf336 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse168)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (3, true, 8), (4, true, 8), (5, true, 8), (6, true, 8), (7, true, 8), (8, true, 3), (9, true, 1), (10, true, 2), (11, true, 4), (12, true, 4), (13, true, 4), (14, true, 3), (15, true, 3), (16, true, 3), (17, true, 3), (18, true, 8), (19, true, 2), (21, true, 1), (22, true, 85), (23, true, 8), (24, true, 8), (25, true, 3), (26, true, 8), (27, true, 17), (28, true, 4), (30, true, 4), (31, true, 8), (32, true, 8), (33, true, 8), (34, true, 93), (35, true, 3), (36, true, 8), (37, true, 8), (38, true, 8), (39, true, 3), (41, true, 3), (42, true, 3), (43, true, 11), (44, true, 12), (48, true, 4), (49, true, 4), (50, true, 4), (51, true, 3), (52, true, 3), (53, true, 3), (54, true, 3), (55, true, 11), (56, true, 4), (58, true, 8), (59, true, 3), (60, true, 4), (62, true, 8), (64, true, 8), (65, true, 4), (66, true, 3), (67, true, 3), (68, true, 11), (69, true, 3), (70, true, 3), (71, true, 11), (72, true, 1), (73, true, 2), (74, true, 11), (77, true, 11), (78, true, 3), (79, true, 1), (80, true, 8), (81, true, 93), (82, true, 8), (83, true, 8), (84, false, 85), (86, true, 16), (89, true, 25), (90, true, 12), (91, true, 101), (92, true, 24), (93, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse168_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf337 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse168)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (3, true, 6), (5, true, 6), (6, true, 6), (7, true, 6), (8, true, 1), (10, true, 1), (11, true, 3), (12, true, 3), (13, true, 3), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 1), (19, true, 4), (20, true, 3), (22, true, 39), (23, true, 6), (25, true, 1), (26, true, 5), (29, true, 3), (30, true, 3), (31, true, 3), (32, true, 6), (33, true, 6), (34, true, 45), (35, true, 1), (36, true, 6), (37, true, 6), (38, true, 6), (39, true, 1), (40, true, 1), (42, true, 1), (43, true, 7), (45, true, 6), (46, true, 6), (47, true, 6), (48, true, 3), (49, true, 3), (50, true, 3), (51, true, 1), (52, true, 1), (53, true, 1), (54, true, 1), (55, true, 7), (56, true, 6), (57, true, 3), (59, true, 1), (60, true, 3), (61, true, 6), (63, true, 3), (64, true, 6), (66, true, 1), (67, true, 1), (68, true, 7), (69, true, 1), (70, true, 1), (71, true, 7), (72, true, 1), (75, true, 3), (76, true, 4), (77, true, 7), (78, true, 1), (79, true, 2), (80, true, 6), (81, true, 45), (82, true, 6), (83, true, 6), (84, false, 39), (86, true, 6), (89, true, 5), (90, true, 6), (91, true, 51), (92, true, 18), (93, true, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse168_subset r hr


end ProofLab.Erdos1011N41
