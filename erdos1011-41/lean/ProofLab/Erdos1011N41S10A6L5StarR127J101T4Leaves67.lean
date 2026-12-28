import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse67

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf134 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse67)
    (cert := [(0, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (13, true, 2), (15, true, 1), (16, true, 1), (18, true, 1), (19, true, 2), (21, true, 2), (23, true, 2), (26, true, 2), (27, true, 4), (29, true, 14), (30, true, 2), (33, true, 1), (34, true, 1), (37, true, 1), (38, true, 2), (40, true, 2), (42, true, 2), (44, true, 2), (46, true, 4), (48, true, 1), (49, true, 1), (50, true, 1), (53, true, 2), (55, true, 2), (56, true, 2), (57, true, 2), (59, true, 4), (60, true, 1), (61, true, 1), (62, true, 1), (64, true, 2), (67, true, 2), (68, true, 1), (69, true, 1), (71, true, 2), (72, true, 2), (75, true, 2), (76, true, 4), (78, true, 2), (79, true, 2), (80, true, 16), (81, true, 2), (83, true, 2), (84, true, 4), (86, true, 2), (88, true, 4), (89, true, 1), (90, true, 2), (91, true, 16), (92, true, 2), (94, false, 4), (97, false, 14), (101, true, 20), (102, true, 2), (104, true, 2), (105, true, 2), (106, true, 2), (107, false, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse67_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf135 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse67)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (5, true, 2), (8, true, 2), (9, true, 2), (11, true, 2), (12, true, 2), (14, true, 1), (17, true, 1), (18, true, 1), (20, true, 2), (22, true, 2), (24, true, 2), (25, true, 2), (28, true, 4), (29, true, 16), (31, true, 2), (32, true, 1), (35, true, 1), (36, true, 1), (39, true, 2), (41, true, 2), (43, true, 2), (45, true, 2), (47, true, 4), (48, true, 1), (49, true, 1), (51, true, 1), (52, true, 2), (54, true, 2), (56, true, 2), (57, true, 2), (58, true, 4), (61, true, 1), (62, true, 1), (63, true, 1), (65, true, 2), (66, true, 2), (67, true, 1), (69, true, 1), (70, true, 1), (71, true, 1), (73, true, 2), (74, true, 2), (77, true, 4), (78, true, 2), (79, true, 2), (80, true, 18), (82, true, 2), (83, true, 2), (85, true, 4), (87, true, 2), (88, true, 4), (89, true, 1), (90, true, 2), (91, true, 18), (92, true, 2), (93, true, 2), (94, false, 4), (97, false, 16), (101, true, 22), (102, true, 2), (104, true, 2), (105, true, 2), (106, true, 2), (107, true, 2), (108, false, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse67_subset r hr


end ProofLab.Erdos1011N41
