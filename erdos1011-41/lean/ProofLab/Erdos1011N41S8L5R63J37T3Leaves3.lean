import ProofLab.Erdos1011N41S8L5R63J37T3Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse3)
    (cert := [(0, true, 5), (1, true, 6), (2, true, 2), (3, true, 5), (4, true, 3), (5, true, 3), (6, true, 3), (7, true, 2), (8, true, 1), (9, true, 1), (10, true, 3), (11, true, 3), (13, true, 3), (14, true, 3), (16, true, 3), (17, true, 12), (20, true, 66), (21, true, 3), (22, true, 5), (23, true, 3), (24, true, 34), (25, true, 2), (26, true, 5), (28, true, 3), (29, true, 11), (30, true, 1), (31, true, 1), (32, true, 2), (33, true, 2), (34, true, 2), (35, true, 4), (36, true, 5), (37, true, 15), (38, true, 3), (39, true, 11), (40, true, 4), (41, true, 3), (42, true, 2), (43, true, 1), (44, true, 4), (45, true, 1), (46, true, 9), (47, true, 6), (48, true, 2), (49, true, 3), (51, true, 11), (53, true, 9), (54, true, 17), (56, true, 8), (57, true, 2), (58, true, 2), (59, true, 8), (60, true, 3), (61, true, 5), (62, true, 16), (63, true, 3), (64, true, 2), (65, true, 2), (66, true, 2), (67, true, 2), (68, true, 2), (69, true, 2), (70, true, 2), (71, true, 2), (72, true, 2), (73, true, 2), (74, true, 2), (75, true, 2), (76, true, 2), (77, true, 2), (78, true, 2), (79, true, 2), (80, true, 2), (81, true, 2), (82, true, 2), (83, true, 2), (85, false, 3), (86, false, 66), (88, false, 15), (89, false, 37), (90, false, 9), (92, true, 15)])
    (bcert := [(1188, false, 2), (1189, false, 2), (1190, false, 2), (1192, false, 2), (1196, false, 2), (1197, false, 2), (1198, false, 2), (1204, false, 2), (1206, false, 2), (1220, false, 2), (1222, false, 2), (1224, false, 2), (1228, false, 2), (1230, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse3)
    (cert := [(0, true, 1), (2, true, 1), (3, true, 1), (5, true, 1), (6, true, 1), (10, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (17, true, 4), (18, true, 1), (19, true, 5), (20, true, 16), (21, true, 1), (22, true, 1), (23, true, 1), (24, true, 6), (26, true, 1), (27, true, 1), (29, true, 3), (37, true, 1), (39, true, 3), (42, true, 1), (43, true, 1), (46, true, 3), (47, true, 2), (50, true, 1), (51, true, 3), (52, true, 3), (54, true, 5), (55, true, 1), (56, true, 1), (59, true, 2), (60, true, 1), (61, true, 1), (62, true, 4), (63, true, 1), (85, false, 1), (86, false, 16), (88, false, 5), (89, false, 7), (90, false, 3), (91, true, 6)])
    (bcert := [(294, false, 3), (300, false, 2), (302, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
