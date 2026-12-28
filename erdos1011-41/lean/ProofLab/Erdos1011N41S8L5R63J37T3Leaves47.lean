import ProofLab.Erdos1011N41S8L5R63J37T3Sparse47

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf94 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1188, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1188, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse47)
    (cert := [(0, true, 15), (2, true, 6), (3, true, 15), (4, true, 11), (5, true, 12), (6, true, 1), (7, true, 1), (8, true, 1), (9, true, 6), (10, true, 6), (11, true, 6), (12, true, 3), (14, true, 54), (17, true, 12), (18, true, 12), (19, true, 66), (20, true, 3), (21, true, 3), (22, true, 3), (24, true, 12), (25, true, 6), (27, true, 6), (28, true, 48), (29, true, 3), (31, true, 12), (33, true, 12), (34, true, 3), (35, true, 3), (36, true, 3), (37, true, 3), (39, true, 9), (40, true, 9), (43, true, 12), (44, true, 9), (45, true, 9), (49, true, 12), (50, true, 18), (51, true, 12), (52, true, 3), (53, true, 12), (54, true, 12), (57, true, 24), (58, true, 6), (59, true, 3), (60, true, 3), (61, true, 9), (62, true, 6), (63, true, 15), (64, true, 69), (65, true, 6), (66, true, 3), (67, true, 3), (69, true, 12), (75, false, 54), (76, true, 12), (77, false, 54), (78, true, 78)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse47_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf95 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1188, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1188, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse47)
    (cert := [(0, true, 15), (1, true, 12), (3, true, 27), (4, true, 23), (5, true, 24), (6, true, 1), (7, true, 1), (8, true, 1), (9, true, 12), (10, true, 12), (11, true, 12), (13, true, 3), (15, true, 24), (16, true, 24), (20, true, 3), (21, true, 3), (23, true, 3), (24, true, 96), (25, true, 12), (26, true, 24), (27, true, 12), (28, true, 72), (29, true, 3), (30, true, 24), (32, true, 24), (33, true, 24), (34, true, 3), (35, true, 3), (36, true, 3), (37, true, 87), (38, true, 96), (39, true, 6), (40, true, 15), (41, true, 15), (42, true, 24), (44, true, 15), (46, true, 21), (47, true, 9), (48, true, 15), (50, true, 36), (51, true, 24), (52, true, 3), (53, true, 24), (55, true, 24), (56, true, 48), (58, true, 12), (59, true, 3), (60, true, 3), (61, true, 15), (62, true, 12), (63, true, 27), (64, true, 27), (65, true, 24), (66, true, 3), (67, true, 87), (68, false, 96), (69, true, 96), (70, true, 24), (75, false, 84), (76, true, 48), (77, true, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse47_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
