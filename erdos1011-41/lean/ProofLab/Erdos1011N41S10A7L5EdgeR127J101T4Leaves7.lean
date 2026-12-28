import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T4Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t4_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 4 ++ [⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(781, (1 : Int))], some (1 : Int), none⟩, ⟨[(873, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 4 ++ [⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(781, (1 : Int))], some (1 : Int), none⟩, ⟨[(873, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t4_sparse7)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 14), (18, true, 2), (30, true, 1), (31, true, 1), (32, true, 1), (36, true, 2), (42, true, 12), (44, true, 1), (45, true, 1), (46, true, 1), (50, true, 2), (52, true, 1), (53, true, 2), (54, true, 14), (56, true, 2), (57, true, 1), (58, true, 1), (63, true, 2), (65, true, 1), (66, true, 1), (67, true, 1), (68, true, 2), (69, true, 1), (70, true, 2), (71, true, 1), (73, true, 2), (75, true, 2), (77, true, 2), (78, true, 2), (79, true, 4), (83, true, 1), (85, true, 2), (88, true, 2), (92, true, 18), (93, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t4_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t4_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 4 ++ [⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(781, (1 : Int))], some (1 : Int), none⟩, ⟨[(873, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 4 ++ [⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(781, (1 : Int))], some (1 : Int), none⟩, ⟨[(873, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t4_sparse7)
    (cert := [(0, true, 62), (2, true, 62), (3, true, 68), (6, true, 68), (7, true, 62), (8, true, 62), (9, true, 68), (10, true, 68), (11, true, 68), (12, true, 68), (13, true, 68), (14, true, 68), (15, true, 68), (16, true, 68), (17, true, 68), (18, true, 68), (19, true, 6), (20, true, 6), (21, true, 6), (22, true, 6), (23, true, 6), (24, true, 6), (25, true, 6), (26, true, 6), (27, true, 6), (28, true, 6), (29, true, 6), (30, true, 31), (31, true, 31), (32, true, 31), (33, true, 6), (34, true, 6), (35, true, 6), (37, true, 6), (38, true, 6), (39, true, 6), (40, true, 6), (41, true, 6), (43, true, 68), (44, true, 31), (45, true, 31), (46, true, 31), (47, true, 6), (48, true, 6), (49, true, 6), (51, true, 6), (52, true, 31), (53, true, 68), (54, true, 68), (55, true, 62), (56, true, 62), (57, true, 31), (58, true, 31), (59, true, 6), (60, true, 2), (61, true, 4), (62, true, 6), (64, true, 6), (65, true, 31), (66, true, 31), (67, true, 31), (68, true, 62), (69, true, 31), (70, true, 62), (71, true, 31), (72, true, 6), (74, true, 6), (76, true, 6), (80, true, 62), (81, true, 4), (82, true, 2), (84, true, 31), (85, true, 68), (86, true, 68), (87, true, 62), (88, true, 62), (89, true, 6), (92, true, 260), (93, true, 68)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t4_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
