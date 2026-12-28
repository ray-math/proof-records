import ProofLab.Erdos1011N41S9A6L5EdgeR127J101T3Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 3 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(485, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 3 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(485, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R127J101t3_sparse2)
    (cert := [(0, true, 2), (2, true, 4), (4, true, 8), (5, true, 10), (6, true, 10), (7, true, 6), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 16), (14, true, 10), (15, true, 10), (16, true, 60), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 10), (22, true, 60), (23, true, 2), (25, true, 6), (26, true, 12), (27, true, 6), (28, true, 10), (29, true, 50), (31, true, 8), (32, true, 4), (34, true, 8), (35, true, 4), (37, true, 4), (38, true, 8), (39, true, 4), (40, true, 4), (41, true, 10), (43, true, 10), (45, true, 10), (46, true, 10), (47, true, 20), (49, true, 2), (50, true, 2), (51, true, 3), (52, true, 6), (53, true, 10), (54, true, 10), (56, true, 10), (57, true, 60), (59, true, 10), (60, false, 2), (61, false, 6), (62, true, 4), (63, false, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R127J101t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 3 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(485, (1 : Int))], none, some (0 : Int)⟩, ⟨[(488, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 3 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(485, (1 : Int))], none, some (0 : Int)⟩, ⟨[(488, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R127J101t3_sparse2)
    (cert := [(0, true, 10), (1, true, 8), (2, true, 4), (3, true, 10), (5, true, 2), (7, true, 6), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 16), (14, true, 10), (15, true, 10), (16, true, 60), (17, true, 2), (18, true, 2), (19, true, 2), (21, true, 10), (23, true, 2), (24, true, 50), (25, true, 6), (26, true, 12), (27, true, 6), (28, true, 10), (30, true, 10), (31, true, 4), (32, true, 8), (33, true, 50), (34, true, 8), (35, true, 4), (36, true, 4), (38, true, 8), (39, true, 4), (40, true, 4), (42, true, 10), (44, true, 10), (45, true, 10), (46, true, 10), (48, true, 20), (49, true, 2), (50, true, 2), (51, true, 3), (52, true, 6), (54, true, 10), (55, true, 10), (56, true, 10), (58, true, 50), (59, true, 10), (60, false, 2), (61, false, 6), (62, true, 4), (63, true, 10), (64, false, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R127J101t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
