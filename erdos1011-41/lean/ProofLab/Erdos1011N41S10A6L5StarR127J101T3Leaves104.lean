import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse104

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf208 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse104)
    (cert := [(0, true, 5), (1, true, 5), (2, true, 5), (3, true, 5), (4, true, 2), (5, true, 5), (6, true, 29), (7, true, 33), (8, true, 5), (9, true, 3), (10, true, 5), (11, true, 5), (13, true, 5), (14, true, 3), (15, true, 1), (16, true, 5), (17, true, 2), (18, true, 3), (19, true, 5), (20, true, 5), (22, true, 5), (24, true, 5), (27, true, 5), (28, true, 13), (31, true, 28), (32, true, 28), (33, true, 141), (34, true, 5), (35, true, 5), (36, true, 56), (37, true, 5), (38, true, 5), (39, true, 3), (41, true, 4), (42, true, 4), (43, true, 8), (44, true, 5), (45, true, 61), (46, true, 5), (48, true, 146), (49, true, 5), (50, true, 5), (51, true, 5), (52, true, 13), (53, true, 51), (56, true, 8), (57, true, 8), (59, true, 8), (60, true, 5), (61, true, 5), (62, true, 5), (64, true, 5), (65, true, 13), (68, true, 16), (69, true, 5), (71, true, 16), (73, true, 8), (74, true, 16), (75, true, 5), (76, true, 2), (77, true, 1), (78, true, 5), (79, true, 5), (80, true, 13), (81, true, 5), (83, true, 5), (84, true, 13), (85, true, 5), (86, true, 13), (89, true, 13), (90, true, 1), (91, true, 3), (93, true, 5), (94, true, 5), (95, true, 141), (96, true, 5), (97, true, 5), (100, false, 28), (101, false, 28), (104, false, 141), (107, true, 66), (108, true, 66), (109, true, 146), (110, false, 51)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse104_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf209 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse104)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (3, true, 6), (5, true, 6), (7, true, 18), (8, true, 6), (10, true, 1), (12, true, 1), (14, true, 6), (15, true, 6), (18, true, 6), (21, true, 1), (23, true, 1), (25, true, 1), (26, true, 1), (29, true, 3), (30, true, 4), (31, true, 12), (32, true, 12), (33, true, 39), (34, true, 1), (35, true, 6), (36, true, 6), (40, true, 6), (42, true, 6), (43, true, 6), (44, true, 6), (45, true, 30), (46, true, 1), (47, true, 5), (48, true, 45), (49, true, 1), (50, true, 1), (51, true, 1), (52, true, 7), (54, true, 6), (55, true, 6), (57, true, 6), (58, true, 6), (60, true, 1), (61, true, 1), (63, true, 1), (64, true, 1), (65, true, 7), (66, true, 6), (67, true, 6), (69, true, 1), (70, true, 12), (72, true, 6), (74, true, 12), (75, true, 6), (78, true, 1), (79, true, 1), (80, true, 7), (82, true, 1), (83, true, 1), (84, true, 7), (85, true, 1), (87, true, 4), (88, true, 3), (89, true, 7), (91, true, 1), (92, true, 2), (93, true, 6), (94, true, 6), (95, true, 39), (96, true, 6), (97, true, 6), (100, false, 12), (101, false, 12), (104, false, 39), (107, true, 12), (108, true, 36), (109, true, 50), (110, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse104_subset r hr


end ProofLab.Erdos1011N41
