import ProofLab.Erdos1011N41S9A6L5EdgeR127J101T2Sparse15

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t2_leaf30 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2 ++ [⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(524, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(485, (1 : Int))], none, some (0 : Int)⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2 ++ [⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(524, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(485, (1 : Int))], none, some (0 : Int)⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R127J101t2_sparse15)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (7, true, 2), (8, true, 2), (9, true, 6), (10, true, 6), (11, true, 6), (12, true, 2), (13, true, 10), (14, true, 6), (15, true, 5), (16, true, 1), (17, true, 1), (18, true, 1), (20, true, 4), (21, true, 1), (22, true, 2), (23, true, 1), (26, true, 1), (27, true, 2), (28, true, 5), (30, true, 2), (31, true, 2), (32, true, 1), (33, true, 1), (34, true, 1), (36, true, 3), (37, true, 2), (38, true, 3), (39, true, 2), (41, true, 4), (42, true, 1), (44, true, 4), (47, true, 2), (48, true, 1), (51, true, 2), (52, true, 2), (53, true, 2), (56, true, 7), (57, true, 5), (58, true, 2), (59, false, 4), (60, true, 4), (61, false, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R127J101t2_sparse15_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t2_leaf31 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2 ++ [⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(524, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(485, (1 : Int))], none, some (0 : Int)⟩, ⟨[(332, (1 : Int))], none, some (0 : Int)⟩, ⟨[(488, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2 ++ [⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(524, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(485, (1 : Int))], none, some (0 : Int)⟩, ⟨[(332, (1 : Int))], none, some (0 : Int)⟩, ⟨[(488, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R127J101t2_sparse15)
    (cert := [(3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 12), (19, true, 2), (22, true, 10), (24, true, 2), (25, true, 2), (27, true, 2), (28, true, 2), (29, true, 2), (30, true, 2), (32, true, 2), (35, true, 10), (36, true, 2), (38, true, 2), (40, true, 2), (43, true, 2), (45, true, 2), (46, true, 2), (47, true, 4), (49, true, 1), (50, true, 2), (52, true, 2), (53, true, 2), (54, true, 4), (56, true, 4), (58, true, 10), (60, true, 2), (62, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R127J101t2_sparse15_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
