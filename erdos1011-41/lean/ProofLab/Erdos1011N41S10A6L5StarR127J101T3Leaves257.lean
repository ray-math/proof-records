import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse257

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf514 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse257)
    (cert := [(0, true, 186), (1, true, 16), (2, true, 16), (3, true, 16), (4, true, 16), (5, true, 16), (6, true, 16), (7, true, 16), (8, true, 6), (9, true, 6), (10, true, 8), (11, true, 8), (13, true, 8), (14, true, 6), (15, true, 6), (16, true, 4), (17, true, 2), (18, true, 6), (20, true, 2), (21, true, 4), (22, true, 16), (23, true, 170), (24, true, 16), (25, true, 16), (26, true, 6), (27, true, 8), (28, true, 16), (29, true, 210), (30, true, 16), (31, true, 8), (32, true, 16), (33, true, 16), (34, true, 10), (35, true, 186), (36, true, 6), (37, true, 16), (38, true, 16), (39, true, 6), (40, true, 6), (41, true, 6), (42, true, 22), (44, true, 8), (45, true, 24), (48, true, 8), (49, true, 8), (50, true, 6), (51, true, 6), (52, true, 6), (53, true, 6), (55, true, 22), (56, true, 16), (58, true, 8), (59, true, 6), (60, true, 8), (61, true, 16), (64, true, 24), (65, true, 6), (66, true, 2), (67, true, 4), (68, true, 22), (69, true, 6), (70, true, 6), (72, true, 22), (73, true, 6), (74, true, 22), (75, true, 22), (78, true, 3), (79, true, 5), (80, true, 186), (81, true, 16), (82, true, 186), (83, true, 16), (85, true, 16), (86, false, 170), (90, true, 16), (91, true, 242), (92, true, 24), (93, true, 196), (94, true, 32), (95, false, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse257_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf515 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse257)
    (cert := [(0, true, 90), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 12), (8, true, 2), (9, true, 2), (10, true, 6), (11, true, 6), (12, true, 6), (14, true, 2), (15, true, 2), (16, true, 2), (18, true, 2), (19, true, 6), (20, true, 8), (23, true, 78), (24, true, 12), (25, true, 12), (26, true, 2), (27, true, 6), (28, true, 12), (29, true, 90), (30, true, 12), (31, true, 6), (32, true, 6), (34, true, 10), (35, true, 90), (36, true, 2), (37, true, 12), (38, true, 12), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 14), (43, true, 6), (46, true, 12), (47, true, 12), (48, true, 6), (49, true, 6), (50, true, 2), (51, true, 2), (52, true, 2), (54, true, 2), (55, true, 14), (56, true, 12), (57, true, 6), (59, true, 2), (60, true, 6), (61, true, 12), (62, true, 6), (63, true, 12), (65, true, 2), (67, true, 2), (68, true, 14), (69, true, 2), (71, true, 2), (72, true, 14), (73, true, 2), (74, true, 14), (76, true, 4), (77, true, 10), (78, true, 1), (79, true, 5), (80, true, 90), (81, true, 12), (82, true, 90), (83, true, 12), (85, true, 12), (86, false, 78), (90, true, 12), (91, true, 114), (93, true, 100), (94, true, 24), (95, true, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse257_subset r hr


end ProofLab.Erdos1011N41
