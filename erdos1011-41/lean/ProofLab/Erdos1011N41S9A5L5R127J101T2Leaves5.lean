import ProofLab.Erdos1011N41S9A5L5R127J101T2Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t2_sparse5)
    (cert := [(2, true, 1), (4, true, 1), (6, true, 2), (7, true, 1), (8, true, 1), (11, true, 1), (12, true, 1), (13, true, 3), (15, true, 2), (16, true, 2), (17, true, 2), (22, true, 1), (23, true, 1), (24, true, 1), (25, true, 1), (27, true, 2), (28, true, 2), (30, true, 2), (35, true, 1), (36, true, 1), (37, true, 1), (38, true, 1), (39, true, 40), (43, true, 6), (46, true, 6), (47, true, 1), (48, true, 5), (49, true, 1), (52, true, 7), (53, true, 1), (54, true, 3), (59, true, 4), (63, true, 4), (66, true, 4), (70, true, 4), (72, true, 2), (73, true, 1), (75, true, 1), (76, true, 1), (77, true, 1), (79, false, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t2_sparse5)
    (cert := [(0, true, 20), (1, true, 20), (2, true, 20), (3, true, 50), (5, true, 20), (6, true, 80), (8, true, 20), (9, true, 10), (10, true, 20), (11, true, 20), (12, true, 20), (14, true, 7), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 7), (19, true, 7), (20, true, 7), (21, true, 7), (22, true, 20), (23, true, 1), (25, true, 6), (26, true, 200), (27, true, 10), (28, true, 10), (29, true, 60), (30, true, 10), (31, true, 7), (32, true, 7), (33, true, 7), (34, true, 7), (35, true, 27), (40, true, 10), (41, true, 10), (42, true, 20), (44, true, 7), (45, true, 30), (50, true, 10), (51, true, 10), (52, true, 10), (53, true, 20), (55, true, 7), (56, true, 2), (57, true, 5), (58, true, 27), (60, true, 7), (61, true, 7), (62, true, 27), (64, true, 7), (65, true, 27), (67, true, 1), (68, true, 13), (69, true, 13), (71, true, 7), (72, true, 3), (74, true, 20), (75, true, 13), (76, true, 20), (77, true, 20), (79, true, 10), (80, false, 20), (81, false, 60), (82, false, 200)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
