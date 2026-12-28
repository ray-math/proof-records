import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse76

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf152 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse76)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 14), (4, true, 14), (6, true, 14), (7, true, 14), (9, true, 14), (11, true, 14), (12, true, 14), (13, true, 10), (15, true, 10), (16, true, 7), (17, true, 7), (19, true, 7), (20, true, 4), (22, true, 6), (23, true, 10), (25, true, 10), (26, true, 6), (27, true, 4), (28, true, 14), (29, true, 4), (30, true, 2), (31, true, 4), (32, true, 46), (33, true, 14), (34, true, 14), (35, true, 14), (36, true, 14), (37, true, 60), (38, true, 224), (41, true, 10), (42, true, 7), (44, true, 7), (45, true, 7), (46, true, 10), (48, true, 10), (51, true, 10), (53, true, 10), (55, true, 24), (57, true, 7), (59, true, 7), (60, true, 7), (61, true, 4), (62, true, 6), (64, true, 10), (66, true, 10), (68, true, 10), (70, true, 24), (71, true, 7), (72, true, 14), (74, true, 10), (75, true, 7), (76, true, 14), (78, true, 14), (79, true, 7), (81, true, 10), (82, true, 10), (83, true, 24), (85, true, 10), (87, true, 10), (89, true, 24), (92, true, 10), (94, true, 24), (95, true, 3), (96, true, 4), (98, true, 14), (99, true, 60), (100, true, 14), (101, true, 14), (102, false, 24), (103, false, 46), (104, true, 116), (105, false, 224)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse76_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf153 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse76)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (8, true, 18), (10, true, 22), (13, true, 8), (14, true, 8), (16, true, 11), (18, true, 11), (19, true, 11), (21, true, 2), (22, true, 6), (23, true, 8), (24, true, 8), (26, true, 8), (28, true, 18), (29, true, 12), (32, true, 230), (33, true, 22), (34, true, 22), (35, true, 22), (36, true, 22), (37, true, 252), (39, true, 22), (40, true, 8), (42, true, 11), (43, true, 11), (45, true, 11), (46, true, 8), (47, true, 8), (49, true, 4), (50, true, 4), (52, true, 8), (54, true, 30), (56, true, 11), (58, true, 11), (60, true, 11), (62, true, 8), (63, true, 8), (65, true, 8), (67, true, 8), (69, true, 30), (71, true, 11), (72, true, 11), (73, true, 11), (74, true, 8), (75, true, 11), (76, true, 11), (77, true, 11), (78, true, 22), (79, true, 11), (80, true, 6), (81, true, 2), (82, true, 8), (83, true, 30), (84, true, 8), (86, true, 8), (88, true, 30), (90, true, 4), (91, true, 4), (93, true, 30), (96, true, 8), (97, true, 3), (98, true, 22), (99, true, 252), (100, true, 22), (101, true, 22), (102, false, 30), (103, false, 230), (104, true, 340), (105, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse76_subset r hr


end ProofLab.Erdos1011N41
