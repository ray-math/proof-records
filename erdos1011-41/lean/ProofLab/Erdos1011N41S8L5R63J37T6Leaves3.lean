import ProofLab.Erdos1011N41S8L5R63J37T6Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t6_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 6 ++ [⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 6 ++ [⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t6_sparse3)
    (cert := [(0, true, 12), (1, true, 5), (2, true, 8), (3, true, 3), (4, true, 13), (5, true, 10), (7, true, 1), (8, true, 3), (9, true, 3), (10, true, 3), (11, true, 1), (12, true, 1), (13, true, 12), (17, true, 1), (18, true, 1), (19, true, 1), (20, true, 3), (21, true, 3), (22, true, 3), (23, true, 1), (24, true, 1), (25, true, 12), (27, true, 1), (28, true, 1), (29, true, 1), (30, true, 1), (31, true, 13), (32, true, 13), (33, true, 13), (34, true, 6), (35, true, 9), (36, true, 12), (37, true, 6), (38, true, 9), (40, true, 3), (41, true, 3), (42, true, 9), (43, true, 6), (44, true, 7), (47, true, 12), (48, true, 1), (49, true, 12), (51, true, 12), (52, true, 12), (53, true, 1), (54, true, 4), (55, true, 1), (56, true, 1), (57, true, 3), (58, true, 3), (59, true, 3), (60, true, 12), (61, true, 25), (62, true, 12), (63, true, 1), (64, false, 12), (65, false, 12), (66, false, 1), (67, true, 39)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t6_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t6_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 6 ++ [⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 6 ++ [⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t6_sparse3)
    (cert := [(0, true, 1), (1, true, 1), (3, true, 1), (4, true, 1), (6, true, 1), (13, true, 7), (14, true, 1), (15, true, 1), (16, true, 8), (25, true, 1), (26, true, 1), (34, true, 1), (35, true, 1), (36, true, 2), (38, true, 1), (39, true, 1), (42, true, 1), (43, true, 1), (45, true, 1), (46, true, 1), (49, true, 2), (50, true, 4), (59, true, 1), (60, true, 1), (61, true, 8), (62, true, 1), (64, false, 7), (65, false, 2), (66, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t6_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
