import ProofLab.Erdos1011N41S9A6L5EdgeR127J101T4Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t4_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 4 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 4 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R127J101t4_sparse4)
    (cert := [(0, true, 6), (2, true, 6), (3, true, 6), (4, true, 6), (5, true, 6), (6, true, 6), (8, true, 6), (9, true, 6), (10, true, 8), (11, true, 6), (12, true, 6), (13, true, 6), (14, true, 2), (15, true, 6), (26, true, 6), (27, true, 6), (28, true, 2), (34, true, 78), (42, true, 14), (45, true, 6), (46, true, 6), (47, true, 2), (48, true, 6), (49, true, 6), (50, true, 2), (53, true, 6), (54, true, 6), (55, true, 2), (57, true, 14), (60, true, 14), (64, true, 14), (65, true, 4), (66, true, 6), (67, true, 4), (68, true, 28), (73, true, 7), (75, true, 6), (82, false, 78)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R127J101t4_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t4_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 4 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 4 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R127J101t4_sparse4)
    (cert := [(0, true, 31), (1, true, 30), (3, true, 1), (5, true, 30), (7, true, 195), (8, true, 30), (9, true, 30), (11, true, 196), (12, true, 196), (13, true, 31), (14, true, 196), (15, true, 31), (16, true, 1), (17, true, 1), (18, true, 1), (19, true, 1), (20, true, 15), (21, true, 15), (22, true, 1), (23, true, 15), (24, true, 1), (25, true, 1), (28, true, 30), (29, true, 1), (30, true, 166), (31, true, 166), (32, true, 152), (33, true, 165), (35, true, 30), (36, true, 15), (37, true, 15), (38, true, 1), (39, true, 15), (40, true, 1), (41, true, 1), (43, true, 30), (44, true, 1), (45, true, 15), (46, true, 15), (47, true, 15), (48, true, 15), (49, true, 15), (50, true, 15), (51, true, 1), (52, true, 30), (53, true, 29), (54, true, 16), (56, true, 30), (58, true, 30), (59, true, 1), (61, true, 30), (62, true, 1), (63, true, 30), (65, true, 30), (69, true, 60), (70, true, 16), (71, true, 15), (72, true, 15), (74, true, 30), (76, true, 165), (77, true, 195), (78, true, 30), (79, true, 1), (81, true, 484), (82, true, 30), (83, false, 165)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R127J101t4_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
