import ProofLab.Erdos1011N41S8L5R61J37T3Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t3_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 3 ++ [⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 3 ++ [⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t3_sparse4)
    (cert := [(0, true, 126), (1, true, 74), (2, true, 60), (3, true, 68), (4, true, 130), (5, true, 14), (6, true, 126), (8, true, 8), (9, true, 4), (10, true, 8), (11, true, 4), (12, true, 62), (14, true, 62), (15, true, 12), (16, true, 4), (17, true, 110), (18, true, 24), (20, true, 12), (21, true, 4), (22, true, 24), (23, true, 552), (25, true, 8), (27, true, 134), (28, true, 2), (30, true, 60), (31, true, 4), (33, true, 126), (34, true, 8), (35, true, 126), (36, true, 134), (37, true, 130), (39, true, 8), (40, true, 4), (41, true, 4), (43, true, 4), (45, true, 134), (46, true, 62), (47, true, 4), (49, true, 116), (50, true, 68), (52, true, 62), (54, true, 120), (55, true, 64), (57, true, 4), (58, true, 134), (60, true, 122), (62, true, 126), (65, true, 256), (66, true, 12), (67, true, 4), (68, true, 1), (69, true, 60), (70, true, 122), (71, true, 130), (72, true, 122), (73, true, 4), (74, true, 8), (75, true, 72), (76, false, 24), (77, false, 552), (78, true, 126), (79, true, 260)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t3_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 3 ++ [⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 3 ++ [⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t3_sparse4)
    (cert := [(0, true, 2), (1, true, 2), (4, true, 2), (6, true, 2), (7, true, 4), (12, true, 6), (13, true, 6), (17, true, 2), (18, true, 2), (19, true, 2), (22, true, 22), (24, true, 2), (26, true, 20), (27, true, 2), (28, true, 2), (29, true, 2), (30, true, 2), (32, true, 14), (38, true, 6), (42, true, 20), (44, true, 6), (46, true, 6), (48, true, 10), (49, true, 2), (51, true, 2), (53, true, 4), (56, true, 12), (58, true, 6), (59, true, 2), (61, true, 4), (63, true, 6), (64, true, 12), (68, true, 3), (70, true, 2), (71, true, 2), (72, true, 2), (75, true, 16), (76, false, 22), (77, true, 2), (78, false, 14), (79, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
