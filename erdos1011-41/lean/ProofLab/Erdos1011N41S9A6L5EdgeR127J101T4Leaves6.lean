import ProofLab.Erdos1011N41S9A6L5EdgeR127J101T4Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t4_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 4 ++ [⟨[(332, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 4 ++ [⟨[(332, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R127J101t4_sparse6)
    (cert := [(0, true, 1), (1, true, 1), (2, true, 1), (3, true, 1), (4, true, 1), (5, true, 1), (6, true, 1), (7, true, 1), (8, true, 1), (9, true, 1), (10, true, 1), (11, true, 1), (13, true, 1), (17, true, 1), (18, true, 1), (19, true, 1), (23, true, 11), (27, true, 2), (28, true, 1), (29, true, 1), (30, true, 1), (31, true, 1), (33, true, 1), (34, true, 1), (37, true, 2), (39, true, 2), (41, true, 1), (42, true, 1), (44, true, 2), (47, true, 4), (49, true, 1), (52, true, 1), (53, true, 1), (54, true, 1), (55, true, 1), (57, false, 11)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R127J101t4_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t4_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 4 ++ [⟨[(332, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 4 ++ [⟨[(332, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R127J101t4_sparse6)
    (cert := [(0, true, 30), (1, true, 30), (2, true, 30), (3, true, 30), (4, true, 30), (5, true, 30), (6, true, 30), (8, true, 30), (9, true, 30), (10, true, 30), (11, true, 30), (12, true, 30), (13, true, 30), (14, true, 6), (15, true, 6), (16, true, 6), (17, true, 5), (19, true, 30), (20, true, 12), (21, true, 30), (22, true, 6), (24, true, 25), (25, true, 6), (26, true, 6), (27, true, 5), (28, true, 12), (29, true, 24), (30, true, 12), (31, true, 24), (32, true, 12), (33, true, 12), (34, true, 24), (35, true, 12), (36, true, 5), (38, true, 5), (40, true, 5), (43, true, 5), (45, true, 15), (46, true, 20), (48, true, 6), (50, true, 5), (51, true, 4), (52, true, 30), (53, true, 30), (54, true, 30), (55, true, 42), (56, true, 30), (57, true, 25)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R127J101t4_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
