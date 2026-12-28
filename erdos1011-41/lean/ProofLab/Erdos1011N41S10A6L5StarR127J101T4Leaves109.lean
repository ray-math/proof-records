import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse109

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf218 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse109)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 1), (10, true, 1), (12, true, 1), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 12), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (23, true, 1), (24, true, 2), (25, true, 12), (26, true, 1), (27, true, 1), (28, true, 10), (30, true, 2), (32, true, 1), (33, true, 1), (35, true, 1), (36, true, 2), (38, true, 2), (39, true, 1), (42, true, 1), (43, true, 2), (45, true, 1), (46, true, 1), (47, true, 1), (51, true, 2), (53, true, 2), (56, true, 2), (59, true, 1), (61, true, 2), (62, true, 2), (63, true, 2), (64, true, 2), (65, true, 2), (66, false, 2), (68, true, 16), (69, true, 2), (70, true, 2), (71, true, 4), (73, true, 14), (74, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse109_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf219 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse109)
    (cert := [(0, true, 48), (1, true, 48), (2, true, 48), (3, true, 48), (4, true, 48), (5, true, 48), (9, true, 27), (10, true, 21), (11, true, 6), (12, true, 27), (13, true, 40), (15, true, 48), (16, true, 48), (17, true, 48), (18, true, 48), (19, true, 48), (20, true, 48), (21, true, 48), (22, true, 6), (23, true, 21), (24, true, 48), (25, true, 48), (26, true, 27), (27, true, 27), (29, true, 48), (31, true, 40), (32, true, 27), (34, true, 27), (35, true, 27), (36, true, 8), (37, true, 32), (38, true, 42), (39, true, 9), (40, true, 15), (41, true, 9), (42, true, 48), (43, true, 27), (44, true, 6), (45, true, 21), (46, true, 21), (47, true, 21), (48, true, 12), (49, true, 6), (50, true, 32), (52, true, 8), (53, true, 16), (54, true, 8), (55, true, 16), (57, true, 40), (58, true, 3), (59, true, 16), (60, true, 5), (61, true, 48), (62, true, 48), (63, true, 48), (64, true, 48), (65, true, 48), (66, false, 40), (68, true, 144), (69, true, 48), (70, true, 48), (71, true, 96), (73, true, 96), (74, true, 48)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse109_subset r hr


end ProofLab.Erdos1011N41
