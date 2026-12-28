import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(653, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(653, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse2)
    (cert := [(30, true, 1), (34, true, 1), (35, true, 1), (36, true, 1), (85, false, 1), (86, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse2_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse2)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 14), (4, true, 14), (5, true, 14), (6, true, 14), (7, true, 14), (8, true, 14), (9, true, 14), (10, true, 189), (11, true, 6), (12, true, 2), (13, true, 2), (14, true, 6), (15, true, 14), (16, true, 14), (17, true, 14), (18, true, 14), (19, true, 14), (20, true, 14), (21, true, 4), (22, true, 4), (23, true, 8), (24, true, 8), (25, true, 8), (26, true, 8), (27, true, 14), (28, true, 14), (29, true, 48), (31, true, 14), (32, true, 14), (33, true, 62), (37, true, 477), (38, true, 8), (39, true, 28), (40, true, 28), (41, true, 14), (42, true, 14), (43, true, 8), (44, true, 8), (45, true, 8), (46, true, 8), (47, true, 36), (48, true, 28), (49, true, 28), (50, true, 28), (51, true, 8), (52, true, 8), (53, true, 8), (54, true, 8), (55, true, 36), (56, true, 175), (57, true, 35), (58, true, 21), (59, true, 8), (60, true, 56), (61, true, 28), (62, true, 56), (63, true, 28), (64, true, 8), (65, true, 8), (66, true, 6), (67, true, 30), (68, true, 8), (69, true, 8), (70, true, 36), (71, true, 8), (72, true, 36), (73, true, 36), (74, true, 8), (75, true, 6), (76, true, 14), (77, true, 14), (78, true, 62), (79, true, 14), (80, true, 14), (81, false, 477), (82, false, 175), (83, false, 48), (85, true, 90)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse2_subset r hr


end ProofLab.Erdos1011N41
