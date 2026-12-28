import ProofLab.Erdos1011N41S8L5R61J37T4Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t4_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 4 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 4 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t4_sparse1)
    (cert := [(0, true, 8), (1, true, 8), (3, true, 6), (4, true, 8), (5, true, 8), (6, true, 6), (9, true, 6), (10, true, 8), (11, true, 8), (12, true, 2), (13, true, 4), (16, true, 2), (18, true, 8), (19, true, 82), (20, true, 8), (22, true, 14), (25, true, 14), (28, true, 2), (32, true, 2), (34, true, 8), (35, true, 6), (37, true, 28), (39, true, 4), (40, true, 8), (41, true, 2), (42, true, 28), (45, true, 2), (47, true, 2), (48, true, 2), (50, true, 4), (51, true, 4), (52, true, 8), (58, true, 2), (59, true, 5), (60, true, 8), (61, true, 8), (62, true, 8), (64, true, 8), (65, true, 8), (67, false, 82)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t4_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 4 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 4 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t4_sparse1)
    (cert := [(0, true, 8), (2, true, 26), (4, true, 26), (5, true, 26), (6, true, 18), (7, true, 8), (8, true, 24), (10, true, 20), (11, true, 26), (13, true, 18), (14, true, 8), (15, true, 10), (17, true, 8), (18, true, 26), (20, true, 26), (21, true, 10), (23, true, 34), (24, true, 214), (26, true, 44), (27, true, 8), (28, true, 10), (29, true, 8), (30, true, 8), (31, true, 8), (32, true, 10), (33, true, 14), (35, true, 30), (36, true, 34), (37, true, 34), (38, true, 4), (40, true, 44), (43, true, 88), (44, true, 8), (45, true, 6), (46, true, 4), (47, true, 10), (49, true, 10), (51, true, 26), (52, true, 12), (53, true, 16), (54, true, 8), (55, true, 8), (56, true, 8), (57, true, 5), (59, true, 17), (60, true, 34), (61, true, 34), (62, true, 26), (63, true, 8), (64, true, 26), (65, true, 26), (68, false, 8), (69, false, 8), (70, false, 214)])
    (bcert := [(302, false, 16)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
