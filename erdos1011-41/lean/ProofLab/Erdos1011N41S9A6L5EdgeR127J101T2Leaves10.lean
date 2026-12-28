import ProofLab.Erdos1011N41S9A6L5EdgeR127J101T2Sparse10

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t2_leaf20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2 ++ [⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2 ++ [⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R127J101t2_sparse10)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 8), (10, true, 8), (11, true, 8), (12, true, 2), (13, true, 14), (14, true, 8), (15, true, 7), (19, true, 1), (20, true, 1), (22, true, 1), (27, true, 6), (32, true, 2), (33, true, 1), (34, true, 2), (35, true, 1), (38, true, 7), (39, true, 1), (46, true, 1), (47, true, 1), (48, true, 1), (49, true, 3), (51, true, 2), (52, true, 3), (54, true, 2), (57, true, 6), (58, true, 4), (59, true, 1), (61, true, 6), (65, true, 2), (68, true, 1), (71, true, 2), (72, true, 2), (73, true, 2), (75, true, 7), (76, true, 2), (79, true, 11), (80, true, 2), (81, false, 6), (82, false, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R127J101t2_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t2_leaf21 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2 ++ [⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2 ++ [⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R127J101t2_sparse10)
    (cert := [(0, true, 12), (3, true, 10), (4, true, 12), (5, true, 10), (6, true, 60), (10, true, 62), (11, true, 62), (12, true, 12), (13, true, 62), (14, true, 12), (15, true, 12), (16, true, 2), (17, true, 2), (18, true, 2), (21, true, 2), (23, true, 2), (24, true, 2), (25, true, 10), (26, true, 2), (28, true, 62), (29, true, 62), (30, true, 62), (31, true, 50), (34, true, 10), (36, true, 2), (37, true, 10), (38, true, 10), (40, true, 10), (41, true, 2), (42, true, 2), (43, true, 2), (44, true, 10), (45, true, 2), (46, true, 10), (49, true, 10), (50, true, 2), (53, true, 10), (55, true, 10), (56, true, 2), (60, true, 10), (62, true, 2), (63, true, 10), (64, true, 10), (66, true, 20), (67, true, 2), (69, true, 5), (70, true, 10), (71, true, 50), (72, true, 60), (73, true, 10), (74, true, 2), (75, true, 20), (77, true, 12), (80, true, 10), (82, true, 186), (83, false, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R127J101t2_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
