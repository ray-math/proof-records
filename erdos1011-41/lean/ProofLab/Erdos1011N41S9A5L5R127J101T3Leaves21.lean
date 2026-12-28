import ProofLab.Erdos1011N41S9A5L5R127J101T3Sparse21

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t3_leaf42 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(328, (1 : Int))], none, some (0 : Int)⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(328, (1 : Int))], none, some (0 : Int)⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t3_sparse21)
    (cert := [(0, true, 10), (2, true, 10), (3, true, 5), (4, true, 5), (5, true, 5), (6, true, 5), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 20), (11, true, 15), (12, true, 15), (13, true, 15), (14, true, 15), (15, true, 5), (18, true, 10), (19, true, 5), (20, true, 15), (21, true, 5), (22, true, 110), (23, true, 15), (24, true, 15), (26, true, 65), (29, true, 30), (30, true, 19), (31, true, 19), (32, true, 7), (33, true, 19), (34, true, 19), (35, true, 7), (36, true, 24), (37, true, 34), (40, true, 20), (42, true, 45), (44, true, 30), (45, true, 30), (47, true, 30), (49, true, 30), (50, true, 10), (51, true, 10), (52, true, 10), (53, true, 15), (54, true, 10), (55, true, 10), (56, true, 5), (57, true, 5), (58, true, 15), (60, true, 15), (63, true, 5), (64, false, 5), (65, false, 110), (66, false, 80)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t3_sparse21_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t3_leaf43 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(328, (1 : Int))], none, some (0 : Int)⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(328, (1 : Int))], none, some (0 : Int)⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t3_sparse21)
    (cert := [(0, true, 2), (1, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (11, true, 1), (12, true, 1), (13, true, 1), (15, true, 2), (16, true, 4), (17, true, 4), (18, true, 2), (21, true, 2), (22, true, 2), (23, true, 1), (24, true, 1), (25, true, 2), (27, true, 6), (28, true, 4), (29, true, 2), (31, true, 3), (33, true, 1), (35, true, 2), (38, true, 1), (39, true, 1), (41, true, 3), (43, true, 2), (46, true, 2), (48, true, 2), (49, true, 2), (51, true, 2), (53, true, 1), (54, true, 2), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 4), (59, true, 2), (62, true, 2), (63, true, 10), (64, false, 2), (65, false, 2), (66, true, 5), (67, false, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t3_sparse21_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
