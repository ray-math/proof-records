import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse54

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf108 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse54)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 14), (4, true, 6), (5, true, 8), (6, true, 14), (7, true, 14), (8, true, 11), (9, true, 3), (10, true, 8), (11, true, 11), (13, true, 14), (14, true, 42), (15, true, 14), (16, true, 14), (17, true, 14), (18, true, 8), (19, true, 3), (20, true, 14), (21, true, 14), (22, true, 11), (23, true, 11), (24, true, 14), (26, true, 14), (27, true, 14), (28, true, 28), (31, true, 11), (32, true, 9), (33, true, 2), (34, true, 11), (35, true, 14), (37, true, 1), (40, true, 24), (41, true, 14), (42, true, 5), (43, true, 6), (44, true, 5), (45, true, 3), (46, true, 3), (47, true, 3), (48, true, 3), (49, true, 16), (50, true, 8), (51, true, 14), (53, true, 14), (55, true, 14), (57, true, 14), (58, true, 4), (59, true, 3), (61, true, 14), (62, true, 14), (63, true, 14), (64, true, 14), (67, true, 70), (69, true, 14), (70, true, 28), (71, true, 14), (72, true, 14), (73, false, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse54_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf109 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse54)
    (cert := [(0, true, 28), (1, true, 28), (2, true, 28), (3, true, 28), (4, true, 24), (5, true, 4), (6, true, 28), (7, true, 28), (8, true, 16), (9, true, 12), (10, true, 4), (11, true, 8), (12, true, 8), (13, true, 14), (14, true, 28), (15, true, 28), (16, true, 28), (17, true, 28), (18, true, 4), (19, true, 12), (20, true, 28), (21, true, 28), (22, true, 16), (23, true, 16), (24, true, 28), (25, true, 14), (26, true, 28), (27, true, 14), (29, true, 28), (30, true, 28), (31, true, 16), (32, true, 16), (34, true, 16), (36, true, 14), (37, true, 24), (38, true, 8), (39, true, 12), (41, true, 28), (42, true, 12), (43, true, 4), (45, true, 4), (46, true, 12), (47, true, 20), (48, true, 12), (50, true, 4), (52, true, 14), (54, true, 14), (55, true, 14), (56, true, 14), (58, true, 2), (59, true, 5), (60, true, 7), (61, true, 28), (62, true, 28), (63, true, 28), (64, true, 28), (67, true, 84), (69, true, 28), (70, true, 56), (71, true, 28), (72, true, 42), (73, true, 56)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse54_subset r hr


end ProofLab.Erdos1011N41
