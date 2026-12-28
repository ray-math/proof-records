import ProofLab.Erdos1011N41S9A5L5R127J101T3Sparse23

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t3_leaf46 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(328, (1 : Int))], none, some (0 : Int)⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(328, (1 : Int))], none, some (0 : Int)⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t3_sparse23)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 19), (3, true, 19), (4, true, 18), (5, true, 1), (6, true, 1), (7, true, 20), (8, true, 20), (9, true, 20), (10, true, 9), (11, true, 9), (12, true, 9), (15, true, 20), (16, true, 21), (17, true, 21), (18, true, 20), (19, true, 1), (20, true, 20), (21, true, 9), (22, true, 40), (24, true, 9), (26, true, 9), (28, true, 20), (31, true, 11), (32, true, 11), (33, true, 7), (34, true, 11), (35, true, 11), (36, true, 7), (37, true, 18), (40, true, 12), (41, true, 11), (42, true, 6), (43, true, 18), (44, true, 20), (46, true, 20), (47, true, 20), (48, true, 20), (50, true, 9), (52, true, 1), (53, true, 1), (54, true, 1), (55, true, 20), (56, true, 20), (57, true, 21), (58, true, 20), (62, true, 62), (63, false, 1), (64, true, 20), (66, false, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t3_sparse23_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t3_leaf47 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(328, (1 : Int))], none, some (0 : Int)⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(328, (1 : Int))], none, some (0 : Int)⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t3_sparse23)
    (cert := [(0, true, 10), (1, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 5), (11, true, 5), (12, true, 5), (13, true, 6), (14, true, 20), (15, true, 10), (17, true, 20), (18, true, 4), (19, true, 10), (20, true, 10), (21, true, 5), (23, true, 10), (24, true, 5), (25, true, 10), (26, true, 30), (27, true, 20), (29, true, 2), (30, true, 2), (32, true, 10), (33, true, 5), (34, true, 5), (35, true, 5), (36, true, 5), (38, true, 5), (39, true, 5), (40, true, 15), (43, true, 10), (45, true, 4), (46, true, 4), (47, true, 4), (49, true, 4), (50, true, 2), (51, true, 3), (53, true, 10), (54, true, 10), (55, true, 10), (56, true, 10), (57, true, 20), (58, true, 10), (59, true, 26), (61, true, 10), (62, true, 30), (63, false, 10), (64, true, 10), (65, true, 25), (66, true, 10), (67, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t3_sparse23_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
