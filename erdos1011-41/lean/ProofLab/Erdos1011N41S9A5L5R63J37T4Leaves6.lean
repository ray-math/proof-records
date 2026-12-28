import ProofLab.Erdos1011N41S9A5L5R63J37T4Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t4_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 4 ++ [⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 4 ++ [⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t4_sparse6)
    (cert := [(0, true, 8), (2, true, 8), (3, true, 8), (5, true, 8), (8, true, 8), (9, true, 8), (10, true, 8), (11, true, 12), (13, true, 1), (15, true, 1), (16, true, 1), (18, true, 20), (27, true, 96), (28, true, 88), (30, true, 1), (31, true, 8), (32, true, 8), (33, true, 96), (35, true, 1), (36, true, 1), (38, true, 20), (39, true, 1), (42, true, 1), (43, true, 1), (45, true, 8), (47, true, 4), (48, true, 8), (49, true, 6), (50, true, 7), (51, true, 8), (52, true, 20), (55, true, 7), (56, true, 6), (57, true, 8), (58, true, 7), (59, true, 6), (60, true, 8), (62, true, 20), (64, true, 4), (65, true, 8), (66, true, 8), (68, true, 1), (70, true, 9), (72, true, 8), (73, true, 8), (74, false, 88), (75, true, 112), (77, true, 96)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t4_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t4_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 4 ++ [⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 4 ++ [⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t4_sparse6)
    (cert := [(1, true, 6), (4, true, 6), (6, true, 6), (7, true, 6), (9, true, 6), (10, true, 6), (12, true, 3), (14, true, 3), (17, true, 3), (19, true, 4), (20, true, 6), (21, true, 6), (22, true, 6), (23, true, 6), (24, true, 6), (25, true, 6), (26, true, 3), (29, true, 3), (32, true, 6), (33, true, 3), (34, true, 3), (37, true, 3), (38, true, 4), (40, true, 3), (41, true, 3), (44, true, 3), (46, true, 4), (49, true, 6), (50, true, 3), (53, true, 2), (54, true, 2), (55, true, 3), (56, true, 6), (60, true, 6), (61, true, 3), (62, true, 2), (63, true, 2), (67, true, 4), (68, true, 2), (69, true, 1), (71, true, 6), (75, true, 9), (76, true, 39)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t4_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
