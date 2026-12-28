import ProofLab.Erdos1011N41S10A4L5R127J101T3Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l5_R127J101t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 127 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 127 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l5_R127J101t3_sparse2)
    (cert := [(12, true, 30), (13, true, 14), (23, true, 14), (26, true, 14), (28, true, 14), (36, true, 30), (37, true, 30), (38, true, 30), (46, true, 4), (47, true, 10), (50, true, 14), (52, true, 14), (59, true, 14), (63, true, 14), (64, true, 14), (74, true, 12), (75, true, 16), (80, true, 16), (81, true, 6), (82, true, 6), (83, true, 16), (84, true, 2), (87, true, 10), (92, true, 7), (102, true, 90)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l5_R127J101t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l5_R127J101t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 127 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 127 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l5_R127J101t3_sparse2)
    (cert := [(0, true, 55), (1, true, 35), (2, true, 20), (3, true, 375), (4, true, 55), (5, true, 55), (6, true, 55), (7, true, 45), (8, true, 55), (9, true, 55), (10, true, 10), (11, true, 45), (13, true, 53), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 10), (19, true, 10), (20, true, 10), (21, true, 10), (22, true, 10), (23, true, 108), (24, true, 10), (25, true, 108), (27, true, 53), (29, true, 55), (30, true, 5), (31, true, 5), (32, true, 10), (33, true, 10), (34, true, 10), (35, true, 10), (39, true, 55), (40, true, 55), (41, true, 375), (42, true, 10), (43, true, 10), (44, true, 10), (45, true, 10), (46, true, 51), (47, true, 57), (48, true, 10), (49, true, 108), (51, true, 320), (52, true, 2), (53, true, 106), (54, true, 10), (55, true, 10), (56, true, 10), (57, true, 10), (58, true, 10), (59, true, 55), (60, true, 53), (61, true, 10), (62, true, 108), (64, true, 55), (65, true, 51), (66, true, 2), (67, true, 5), (68, true, 5), (69, true, 10), (70, true, 10), (71, true, 10), (72, true, 10), (73, true, 10), (74, true, 216), (76, true, 10), (77, true, 167), (78, true, 10), (79, true, 39), (85, true, 4), (86, true, 212), (88, true, 10), (89, true, 5), (90, true, 5), (91, true, 10), (92, true, 44), (93, true, 55), (94, true, 55), (95, true, 55), (96, true, 55), (97, true, 45), (98, true, 55), (99, true, 55), (101, true, 430), (102, false, 320)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l5_R127J101t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
