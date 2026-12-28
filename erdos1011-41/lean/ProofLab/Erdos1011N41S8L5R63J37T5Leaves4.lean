import ProofLab.Erdos1011N41S8L5R63J37T5Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t5_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 5 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(205, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 5 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(205, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t5_sparse4)
    (cert := [(0, true, 24), (1, true, 12), (2, true, 28), (5, true, 28), (6, true, 4), (8, true, 4), (10, true, 6), (11, true, 6), (13, true, 6), (14, true, 4), (15, true, 4), (18, true, 4), (19, true, 12), (24, true, 4), (25, true, 28), (26, true, 6), (27, true, 15), (28, true, 6), (30, true, 6), (31, true, 4), (32, true, 4), (34, true, 9), (35, true, 4), (36, true, 4), (37, true, 4), (38, true, 36), (39, true, 18), (40, true, 24), (42, true, 4), (43, true, 28), (44, true, 28), (45, true, 18), (46, true, 12), (48, true, 9), (49, true, 12), (50, true, 18), (52, true, 6), (53, true, 6), (54, true, 30), (57, true, 16), (59, true, 9), (61, true, 4), (63, true, 9), (64, true, 15), (65, true, 18), (66, true, 4), (67, true, 4), (70, true, 4), (72, true, 4), (73, true, 6), (74, true, 3), (75, true, 3), (76, true, 24), (77, true, 28), (78, true, 12), (80, true, 4), (81, false, 9), (82, false, 4), (83, false, 4), (84, false, 12), (85, true, 28), (86, true, 15), (89, true, 78), (90, true, 56)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t5_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t5_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 5 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(205, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 5 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(205, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t5_sparse4)
    (cert := [(0, true, 16), (2, true, 16), (3, true, 1), (4, true, 6), (5, true, 12), (7, true, 13), (9, true, 3), (12, true, 3), (15, true, 3), (16, true, 97), (17, true, 1), (18, true, 2), (20, true, 13), (21, true, 16), (22, true, 110), (23, true, 3), (29, true, 3), (32, true, 3), (33, true, 13), (34, true, 13), (35, true, 3), (36, true, 3), (37, true, 3), (41, true, 3), (45, true, 7), (46, true, 13), (47, true, 6), (48, true, 26), (49, true, 13), (50, true, 13), (51, true, 3), (55, true, 16), (56, true, 10), (58, true, 13), (60, true, 13), (61, true, 3), (62, true, 26), (64, true, 52), (66, true, 3), (67, true, 1), (68, true, 2), (69, true, 3), (71, true, 3), (74, true, 13), (76, true, 16), (77, true, 113), (78, true, 13), (79, true, 3), (81, false, 26), (82, false, 3), (83, false, 3), (84, true, 139), (85, false, 97)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t5_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
