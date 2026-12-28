import ProofLab.Erdos1011N41S10A4L5R127J101T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l5_R127J101t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 127 101 3 ++ [⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 127 101 3 ++ [⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l5_R127J101t3_sparse1)
    (cert := [(4, true, 5), (14, true, 5), (15, true, 2), (25, true, 2), (29, true, 2), (33, true, 2), (39, true, 5), (40, true, 5), (49, true, 2), (52, true, 2), (55, true, 2), (61, true, 2), (64, true, 2), (68, true, 2), (74, true, 2), (75, true, 3), (77, true, 1), (78, true, 3), (81, true, 3), (82, true, 1), (86, true, 1), (87, true, 3), (91, true, 1), (99, true, 5), (100, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l5_R127J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l5_R127J101t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 127 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 127 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l5_R127J101t3_sparse1)
    (cert := [(0, true, 18), (1, true, 18), (2, true, 18), (3, true, 21), (4, true, 89), (5, true, 15), (6, true, 18), (7, true, 21), (8, true, 192), (9, true, 9), (10, true, 12), (11, true, 21), (12, true, 21), (13, true, 21), (14, true, 68), (15, true, 75), (16, true, 3), (17, true, 3), (18, true, 3), (19, true, 3), (20, true, 3), (21, true, 3), (22, true, 3), (23, true, 3), (24, true, 3), (25, true, 56), (26, true, 40), (27, true, 3), (28, true, 82), (30, true, 14), (31, true, 21), (32, true, 21), (33, true, 54), (34, true, 3), (35, true, 3), (36, true, 3), (37, true, 3), (38, true, 3), (41, true, 171), (42, true, 384), (43, true, 171), (44, true, 3), (45, true, 192), (46, true, 3), (47, true, 3), (48, true, 3), (50, true, 96), (51, true, 3), (52, true, 7), (53, true, 89), (54, true, 96), (56, true, 3), (57, true, 3), (58, true, 3), (59, true, 3), (60, true, 3), (62, true, 96), (63, true, 3), (65, true, 89), (66, true, 7), (67, true, 96), (69, true, 3), (70, true, 3), (71, true, 3), (72, true, 3), (73, true, 3), (76, true, 3), (78, true, 4), (79, true, 188), (80, true, 3), (82, true, 89), (83, true, 21), (84, true, 82), (85, true, 192), (88, true, 3), (89, true, 3), (90, true, 3), (91, true, 45), (92, true, 21), (93, true, 21), (94, true, 21), (95, true, 21), (96, true, 18), (97, true, 21), (98, true, 384), (99, false, 192), (100, false, 171), (101, false, 171)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l5_R127J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
