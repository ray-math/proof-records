import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse195

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf390 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(1096, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(1096, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse195)
    (cert := [(35, true, 1), (57, true, 1), (59, true, 1), (60, true, 1), (61, true, 1), (62, true, 1), (64, true, 1), (65, true, 1), (69, true, 1), (70, true, 1), (71, true, 1), (77, false, 1), (83, true, 7)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse195_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf391 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse195)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 72), (8, true, 12), (9, true, 10), (10, true, 12), (11, true, 2), (12, true, 2), (13, true, 12), (14, true, 12), (15, true, 12), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 6), (21, true, 8), (22, true, 132), (23, true, 60), (24, true, 60), (25, true, 90), (26, true, 12), (27, true, 102), (28, true, 2), (29, true, 12), (30, true, 12), (31, true, 12), (32, true, 2), (33, true, 2), (34, true, 2), (36, true, 14), (37, true, 12), (38, true, 12), (39, true, 12), (40, true, 2), (41, true, 2), (42, true, 2), (43, true, 14), (44, true, 12), (45, true, 12), (46, true, 2), (47, true, 24), (48, true, 12), (49, true, 24), (50, true, 12), (51, true, 48), (52, true, 2), (53, true, 14), (54, true, 2), (55, true, 14), (56, true, 14), (58, true, 12), (63, true, 2), (66, true, 1), (67, true, 5), (68, true, 102), (69, true, 12), (71, true, 12), (72, true, 12), (74, false, 90), (75, true, 114), (76, true, 132), (77, false, 2), (78, false, 2), (79, false, 2), (80, false, 2), (81, false, 2), (82, true, 48), (83, false, 60), (84, false, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse195_subset r hr


end ProofLab.Erdos1011N41
