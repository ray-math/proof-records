import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse323

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf646 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse323)
    (cert := [(0, true, 12), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 12), (8, true, 12), (9, true, 10), (12, true, 12), (14, true, 12), (17, true, 12), (18, true, 6), (19, true, 4), (20, true, 12), (21, true, 10), (22, true, 12), (23, true, 2), (24, true, 8), (29, true, 10), (30, true, 12), (31, true, 12), (32, true, 12), (33, true, 12), (34, true, 12), (36, true, 324), (40, true, 22), (42, true, 22), (44, true, 22), (50, true, 12), (52, true, 10), (54, true, 6), (55, true, 12), (56, true, 4), (57, true, 2), (58, true, 12), (59, true, 8), (60, true, 10), (61, true, 12), (66, true, 12), (67, true, 10), (68, true, 44), (71, true, 44), (74, true, 22), (77, true, 44), (78, true, 12), (79, true, 10), (83, true, 22), (86, true, 2), (88, true, 20), (90, true, 2), (92, true, 20), (93, true, 12), (95, true, 10), (97, true, 11), (98, true, 12), (99, true, 12), (101, true, 12), (103, true, 12), (104, true, 24), (105, true, 12), (106, false, 324)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse323_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf647 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse323)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (10, true, 2), (11, true, 2), (13, true, 4), (15, true, 2), (16, true, 2), (17, true, 2), (20, true, 2), (23, true, 2), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 2), (30, true, 4), (32, true, 26), (33, true, 2), (34, true, 42), (35, true, 2), (37, true, 57), (38, true, 14), (39, true, 2), (41, true, 2), (43, true, 1), (45, true, 2), (46, true, 40), (47, true, 2), (48, true, 2), (49, true, 2), (51, true, 4), (53, true, 10), (54, true, 2), (57, true, 2), (61, true, 2), (62, true, 2), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 4), (69, true, 4), (70, true, 2), (72, true, 4), (73, true, 2), (75, true, 3), (76, true, 1), (78, true, 2), (80, true, 2), (81, true, 2), (82, true, 4), (84, true, 2), (85, true, 2), (87, true, 4), (89, true, 2), (91, true, 4), (94, true, 4), (96, true, 1), (98, true, 2), (100, true, 2), (101, true, 2), (103, true, 26), (104, true, 44), (106, true, 57), (107, false, 14), (109, false, 40), (110, false, 3), (111, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse323_subset r hr


end ProofLab.Erdos1011N41
