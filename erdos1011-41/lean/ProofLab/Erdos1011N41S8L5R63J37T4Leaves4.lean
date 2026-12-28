import ProofLab.Erdos1011N41S8L5R63J37T4Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t4_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t4_sparse4)
    (cert := [(0, true, 20), (1, true, 8), (2, true, 10), (3, true, 6), (4, true, 10), (5, true, 8), (6, true, 4), (7, true, 6), (8, true, 6), (9, true, 4), (12, true, 10), (16, true, 10), (17, true, 20), (18, true, 20), (19, true, 14), (24, true, 2), (25, true, 2), (29, true, 92), (31, true, 82), (32, true, 10), (36, true, 10), (37, true, 6), (38, true, 22), (40, true, 4), (44, true, 10), (45, true, 10), (46, true, 2), (48, true, 6), (49, true, 22), (51, true, 10), (52, true, 2), (54, true, 6), (55, true, 6), (59, true, 6), (60, true, 22), (61, true, 18), (62, true, 34), (64, true, 10), (67, true, 6), (69, true, 3), (70, true, 3), (71, true, 20), (72, true, 18), (73, true, 6), (75, true, 4), (76, true, 10), (77, false, 6), (78, false, 92), (79, true, 34), (80, false, 82), (81, false, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t4_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t4_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t4_sparse4)
    (cert := [(0, true, 4), (2, true, 4), (4, true, 3), (5, true, 1), (6, true, 17), (7, true, 3), (10, true, 1), (11, true, 3), (13, true, 3), (14, true, 3), (15, true, 1), (20, true, 3), (21, true, 3), (22, true, 31), (23, true, 14), (26, true, 14), (27, true, 1), (28, true, 1), (29, true, 3), (30, true, 3), (31, true, 35), (33, true, 3), (34, true, 3), (35, true, 1), (39, true, 6), (41, true, 1), (42, true, 1), (43, true, 1), (45, true, 1), (46, true, 1), (47, true, 4), (50, true, 6), (51, true, 9), (53, true, 6), (54, true, 9), (56, true, 3), (57, true, 3), (58, true, 1), (60, true, 6), (61, true, 6), (62, true, 12), (63, true, 3), (65, true, 1), (66, true, 1), (67, true, 4), (68, true, 3), (71, true, 4), (72, true, 4), (73, true, 3), (74, true, 1), (78, false, 3), (80, false, 35), (81, true, 31), (82, false, 14), (83, false, 15)])
    (bcert := [(294, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t4_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
