import ProofLab.Erdos1011N41S9A5L5R63J37T3Sparse21

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t3_leaf42 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t3_sparse21)
    (cert := [(0, true, 14), (1, true, 12), (2, true, 14), (4, true, 14), (5, true, 14), (6, true, 14), (7, true, 2), (8, true, 6), (9, true, 8), (11, true, 8), (15, true, 14), (16, true, 14), (17, true, 14), (18, true, 14), (19, true, 14), (20, true, 14), (21, true, 14), (25, true, 8), (28, true, 8), (29, true, 4), (31, true, 4), (32, true, 14), (34, true, 8), (36, true, 8), (38, true, 8), (42, true, 14), (43, true, 2), (45, true, 4), (46, true, 2), (47, true, 14), (48, true, 14), (50, true, 6), (51, true, 6), (52, true, 10), (53, true, 2), (55, true, 2), (56, true, 6), (57, true, 14), (58, true, 2), (59, true, 14), (62, true, 14), (63, true, 1), (65, true, 6), (67, true, 14), (68, true, 2), (72, true, 14), (73, true, 42), (74, true, 14), (76, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t3_sparse21_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t3_leaf43 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(421, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(421, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t3_sparse21)
    (cert := [(0, true, 42), (2, true, 42), (3, true, 36), (4, true, 42), (5, true, 6), (6, true, 42), (8, true, 24), (9, true, 18), (10, true, 6), (12, true, 12), (13, true, 12), (14, true, 35), (17, true, 42), (18, true, 42), (20, true, 42), (21, true, 42), (22, true, 42), (23, true, 42), (24, true, 42), (25, true, 6), (26, true, 18), (27, true, 24), (30, true, 24), (33, true, 35), (35, true, 24), (37, true, 24), (38, true, 6), (39, true, 18), (40, true, 7), (41, true, 21), (42, true, 7), (43, true, 36), (44, true, 12), (47, true, 18), (48, true, 14), (49, true, 21), (51, true, 36), (52, true, 30), (54, true, 6), (55, true, 42), (56, true, 24), (58, true, 6), (60, true, 35), (61, true, 28), (62, true, 7), (64, true, 3), (65, true, 14), (66, true, 4), (67, true, 42), (68, true, 42), (72, true, 42), (73, true, 84), (74, true, 42), (75, true, 126)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t3_sparse21_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
