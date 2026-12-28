import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse44

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf88 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse44)
    (cert := [(0, true, 48), (1, true, 48), (2, true, 48), (3, true, 48), (4, true, 48), (5, true, 48), (6, true, 48), (7, true, 48), (8, true, 44), (9, true, 48), (10, true, 8), (11, true, 8), (12, true, 27), (13, true, 27), (14, true, 27), (15, true, 8), (16, true, 8), (17, true, 8), (18, true, 8), (19, true, 32), (20, true, 24), (21, true, 360), (24, true, 48), (25, true, 48), (26, true, 408), (27, true, 48), (28, true, 48), (29, true, 8), (30, true, 27), (31, true, 27), (32, true, 21), (33, true, 6), (34, true, 8), (35, true, 8), (36, true, 8), (37, true, 8), (38, true, 56), (39, true, 27), (40, true, 27), (41, true, 27), (42, true, 8), (43, true, 8), (44, true, 8), (45, true, 8), (46, true, 56), (47, true, 18), (48, true, 21), (49, true, 21), (50, true, 15), (51, true, 8), (52, true, 21), (53, true, 21), (54, true, 33), (55, true, 6), (56, true, 48), (57, true, 18), (58, true, 9), (59, true, 3), (60, true, 3), (61, true, 8), (62, true, 8), (63, true, 56), (64, true, 8), (65, true, 8), (66, true, 56), (67, true, 4), (68, true, 4), (69, true, 16), (70, true, 40), (71, true, 56), (72, true, 3), (73, true, 8), (74, true, 13), (75, true, 48), (76, true, 408), (77, true, 48), (78, true, 48), (79, false, 360), (81, true, 504), (82, true, 96)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse44_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf89 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse44)
    (cert := [(21, true, 1), (22, true, 1), (23, true, 1), (76, true, 1), (79, false, 1), (80, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse44_subset r hr


end ProofLab.Erdos1011N41
