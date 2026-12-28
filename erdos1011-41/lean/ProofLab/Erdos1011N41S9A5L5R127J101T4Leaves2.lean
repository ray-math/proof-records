import ProofLab.Erdos1011N41S9A5L5R127J101T4Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t4_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 4 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 4 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t4_sparse2)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 5), (7, true, 5), (8, true, 5), (9, true, 5), (10, true, 5), (11, true, 5), (12, true, 10), (13, true, 5), (14, true, 10), (15, true, 5), (16, true, 5), (17, true, 75), (19, true, 5), (20, true, 5), (21, true, 5), (22, true, 5), (23, true, 15), (25, true, 6), (26, true, 6), (27, true, 3), (28, true, 5), (29, true, 6), (30, true, 6), (31, true, 3), (32, true, 1), (33, true, 11), (34, true, 5), (35, true, 5), (36, true, 5), (37, true, 10), (38, true, 5), (39, true, 5), (41, true, 15), (42, true, 5), (43, true, 5), (44, true, 10), (45, true, 5), (46, true, 5), (48, true, 15), (49, true, 15), (51, true, 5), (53, true, 5), (54, true, 10), (55, true, 10), (56, true, 10), (57, false, 5), (58, false, 5), (59, false, 15), (64, true, 10), (65, true, 10), (66, false, 75)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t4_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 4 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 4 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t4_sparse2)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (7, true, 5), (8, true, 5), (9, true, 5), (12, true, 10), (13, true, 5), (14, true, 10), (15, true, 5), (16, true, 5), (18, true, 10), (24, true, 10), (25, true, 6), (26, true, 6), (27, true, 3), (29, true, 6), (30, true, 6), (31, true, 3), (32, true, 1), (33, true, 11), (34, true, 5), (35, true, 5), (36, true, 5), (37, true, 10), (40, true, 10), (44, true, 10), (47, true, 10), (50, true, 10), (52, true, 5), (53, true, 10), (54, true, 10), (55, true, 10), (56, true, 10), (59, false, 10), (64, true, 10), (65, true, 10), (66, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
