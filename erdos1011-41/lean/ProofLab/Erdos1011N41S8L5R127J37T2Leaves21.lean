import ProofLab.Erdos1011N41S8L5R127J37T2Sparse21

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_leaf42 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t2_sparse21)
    (cert := [(0, true, 3), (1, true, 6), (3, true, 9), (4, true, 5), (6, true, 6), (9, true, 1), (10, true, 1), (11, true, 1), (13, true, 3), (14, true, 3), (18, true, 6), (19, true, 6), (20, true, 3), (21, true, 3), (22, true, 3), (23, true, 6), (24, true, 6), (25, true, 6), (27, true, 6), (28, true, 3), (29, true, 3), (30, true, 36), (33, true, 6), (34, true, 3), (38, true, 6), (40, true, 3), (41, true, 3), (43, true, 3), (45, true, 6), (46, true, 6), (49, true, 6), (52, true, 3), (54, true, 3), (56, true, 6), (58, true, 6), (59, true, 3), (62, true, 6), (66, true, 3), (67, true, 3), (69, true, 3), (71, true, 3), (73, true, 9), (74, true, 9), (75, true, 6), (76, true, 3), (77, true, 3), (79, true, 6), (80, true, 6), (82, true, 12), (83, false, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t2_sparse21_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_leaf43 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t2_sparse21)
    (cert := [(2, true, 4), (3, true, 26), (4, true, 20), (5, true, 6), (6, true, 26), (7, true, 8), (8, true, 26), (12, true, 26), (13, true, 18), (15, true, 26), (16, true, 10), (17, true, 6), (18, true, 26), (24, true, 16), (25, true, 26), (26, true, 26), (27, true, 16), (28, true, 4), (29, true, 2), (31, true, 26), (32, true, 6), (35, true, 148), (36, true, 26), (37, true, 26), (38, true, 52), (39, true, 16), (42, true, 6), (44, true, 10), (45, true, 16), (47, true, 6), (48, true, 16), (50, true, 2), (51, true, 4), (53, true, 6), (55, true, 6), (57, true, 6), (60, true, 16), (61, true, 16), (63, true, 20), (64, true, 22), (65, true, 6), (68, true, 6), (70, true, 3), (72, true, 10), (73, true, 26), (74, true, 26), (75, true, 22), (77, true, 44), (78, true, 26), (80, true, 26), (82, true, 26), (83, true, 10), (84, false, 148)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t2_sparse21_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
