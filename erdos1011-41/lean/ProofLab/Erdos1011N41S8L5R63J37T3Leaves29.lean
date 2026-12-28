import ProofLab.Erdos1011N41S8L5R63J37T3Sparse29

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf58 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse29)
    (cert := [(0, true, 11), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 8), (5, true, 10), (6, true, 2), (8, true, 3), (9, true, 2), (10, true, 2), (11, true, 2), (13, true, 3), (14, true, 2), (15, true, 2), (18, true, 3), (19, true, 3), (20, true, 75), (21, true, 2), (22, true, 10), (23, true, 2), (24, true, 27), (27, true, 3), (28, true, 2), (29, true, 13), (32, true, 2), (33, true, 2), (34, true, 12), (35, true, 3), (37, true, 3), (38, true, 1), (39, true, 2), (41, true, 13), (42, true, 11), (43, true, 7), (44, true, 2), (45, true, 12), (47, true, 12), (48, true, 3), (49, true, 4), (50, true, 11), (51, true, 11), (52, true, 4), (53, true, 2), (55, true, 12), (57, true, 4), (58, true, 8), (59, true, 22), (60, true, 3), (62, true, 7), (63, true, 3), (65, true, 4), (67, true, 2), (68, true, 1), (69, true, 2), (70, true, 13), (71, true, 13), (72, true, 10), (73, true, 3), (74, true, 13), (75, false, 2), (76, false, 75), (77, true, 13), (78, false, 2), (79, false, 12), (80, true, 10), (81, true, 10), (82, false, 3), (83, true, 6), (86, false, 29)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse29_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf59 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse29)
    (cert := [(0, true, 3), (2, true, 2), (3, true, 2), (5, true, 2), (7, true, 2), (8, true, 1), (10, true, 2), (12, true, 1), (16, true, 2), (17, true, 1), (19, true, 1), (20, true, 22), (22, true, 2), (23, true, 2), (25, true, 2), (26, true, 1), (29, true, 3), (30, true, 3), (31, true, 16), (32, true, 2), (33, true, 2), (34, true, 4), (36, true, 1), (37, true, 1), (40, true, 1), (41, true, 3), (42, true, 3), (44, true, 2), (45, true, 4), (46, true, 2), (48, true, 1), (50, true, 3), (51, true, 3), (54, true, 2), (56, true, 4), (58, true, 4), (59, true, 6), (61, true, 1), (62, true, 3), (64, true, 1), (66, true, 2), (68, true, 1), (70, true, 3), (71, true, 1), (72, true, 2), (73, true, 1), (74, true, 3), (75, false, 2), (76, false, 22), (77, true, 6), (78, false, 2), (79, false, 4), (80, true, 2), (81, true, 4), (82, false, 1), (83, true, 1), (86, true, 2), (87, false, 16)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse29_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
