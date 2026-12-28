import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse19

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf38 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse19)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (8, true, 8), (9, true, 8), (10, true, 11), (11, true, 11), (12, true, 11), (13, true, 6), (14, true, 2), (16, true, 4), (17, true, 4), (18, true, 2), (20, true, 6), (21, true, 8), (23, true, 12), (24, true, 18), (25, true, 208), (28, true, 22), (29, true, 22), (30, true, 230), (31, true, 22), (32, true, 8), (33, true, 11), (34, true, 11), (36, true, 11), (37, true, 22), (38, true, 8), (39, true, 8), (40, true, 8), (42, true, 8), (43, true, 30), (44, true, 11), (45, true, 11), (46, true, 11), (47, true, 11), (48, true, 11), (49, true, 11), (50, true, 22), (51, true, 11), (52, true, 8), (54, true, 8), (55, true, 8), (56, true, 8), (57, true, 30), (58, true, 11), (59, true, 22), (60, true, 8), (61, true, 11), (62, true, 22), (63, true, 22), (65, true, 11), (66, true, 8), (68, true, 8), (69, true, 30), (71, true, 8), (72, true, 8), (73, true, 30), (74, true, 30), (76, true, 8), (77, true, 3), (78, true, 22), (79, true, 230), (80, true, 22), (81, true, 22), (82, false, 30), (83, false, 208), (89, true, 22), (90, true, 252), (91, false, 8), (92, true, 22), (93, true, 66), (95, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse19_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf39 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(916, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(916, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse19)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (8, true, 12), (9, true, 12), (10, true, 11), (11, true, 11), (12, true, 11), (13, true, 6), (15, true, 6), (16, true, 2), (17, true, 10), (19, true, 12), (21, true, 8), (22, true, 4), (23, true, 22), (24, true, 12), (25, true, 268), (26, true, 22), (27, true, 44), (29, true, 22), (30, true, 312), (31, true, 22), (32, true, 12), (33, true, 11), (34, true, 11), (35, true, 11), (37, true, 22), (38, true, 12), (39, true, 12), (41, true, 12), (42, true, 12), (43, true, 34), (44, true, 11), (45, true, 11), (46, true, 11), (47, true, 11), (48, true, 11), (49, true, 11), (50, true, 44), (51, true, 11), (52, true, 12), (53, true, 22), (54, true, 12), (55, true, 12), (56, true, 12), (57, true, 34), (58, true, 11), (59, true, 22), (60, true, 12), (61, true, 11), (62, true, 22), (63, true, 11), (64, true, 22), (66, true, 2), (67, true, 10), (68, true, 12), (69, true, 34), (70, true, 2), (71, true, 10), (72, true, 12), (73, true, 34), (74, true, 34), (75, true, 1), (76, true, 10), (78, true, 22), (79, true, 290), (80, true, 22), (81, true, 22), (82, false, 34), (83, false, 268), (89, true, 22), (90, true, 334), (91, false, 12), (92, true, 22), (93, true, 88), (94, true, 66), (95, false, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse19_subset r hr


end ProofLab.Erdos1011N41
