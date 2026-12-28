import ProofLab.Erdos1011N41S8L5R47J37T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R47J37t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 47 37 2 ++ [⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 47 37 2 ++ [⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R47J37t2_sparse2)
    (cert := [(0, true, 21), (2, true, 19), (4, true, 18), (5, true, 12), (6, true, 18), (9, true, 2), (10, true, 1), (13, true, 3), (15, true, 6), (16, true, 12), (17, true, 1), (18, true, 18), (19, true, 3), (20, true, 3), (21, true, 1), (22, true, 18), (24, true, 18), (26, true, 3), (27, true, 21), (28, true, 18), (30, true, 144), (32, true, 1), (33, true, 18), (34, true, 3), (35, true, 3), (36, true, 3), (37, true, 1), (38, true, 18), (40, true, 18), (41, true, 18), (42, true, 6), (43, true, 12), (45, true, 3), (47, true, 2), (48, true, 14), (49, true, 20), (50, true, 6), (51, true, 9), (52, true, 3), (53, true, 18), (54, true, 1), (55, true, 18), (58, true, 36), (59, true, 3), (60, true, 3), (61, true, 3), (62, true, 18), (63, true, 1), (66, true, 36), (68, true, 9), (70, true, 21), (71, true, 21), (72, true, 18), (73, true, 1), (74, true, 2), (75, false, 3), (76, true, 21), (78, false, 18), (79, true, 18), (80, true, 18), (81, false, 144)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R47J37t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R47J37t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 47 37 2 ++ [⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 47 37 2 ++ [⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R47J37t2_sparse2)
    (cert := [(0, true, 4), (1, true, 4), (3, true, 4), (4, true, 4), (6, true, 4), (7, true, 2), (8, true, 2), (11, true, 2), (12, true, 2), (14, true, 2), (15, true, 2), (16, true, 4), (22, true, 4), (23, true, 30), (24, true, 4), (25, true, 2), (27, true, 4), (29, true, 8), (31, true, 4), (39, true, 8), (42, true, 2), (43, true, 2), (44, true, 4), (46, true, 4), (49, true, 14), (56, true, 4), (57, true, 2), (64, true, 2), (65, true, 4), (67, true, 2), (69, true, 1), (70, true, 4), (72, true, 4), (76, true, 4), (79, true, 4), (80, true, 4), (81, true, 4), (82, false, 32)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R47J37t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
