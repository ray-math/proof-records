import ProofLab.Erdos1011N41S8L5R111J37T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J37t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J37t3_sparse1)
    (cert := [(1, true, 1), (2, true, 1), (3, true, 1), (4, true, 1), (6, true, 1), (8, true, 1), (9, true, 1), (10, true, 1), (16, true, 1), (21, true, 4), (25, true, 1), (28, true, 3), (33, true, 1), (34, true, 1), (39, true, 1), (41, true, 1), (44, true, 1), (45, true, 1), (46, true, 1), (48, true, 2), (50, true, 1), (55, true, 1), (57, true, 1), (59, true, 1), (60, true, 1), (65, false, 1), (67, false, 5)])
    (bcert := [(180, false, 1), (292, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J37t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J37t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J37t3_sparse1)
    (cert := [(0, true, 45), (2, true, 5), (4, true, 36), (5, true, 36), (6, true, 36), (7, true, 16), (8, true, 18), (9, true, 4), (10, true, 20), (11, true, 18), (12, true, 9), (13, true, 18), (14, true, 9), (15, true, 20), (17, true, 9), (18, true, 9), (19, true, 9), (20, true, 36), (22, true, 45), (23, true, 186), (24, true, 18), (25, true, 20), (26, true, 9), (27, true, 25), (29, true, 35), (30, true, 18), (31, true, 18), (32, true, 18), (34, true, 58), (35, true, 9), (36, true, 9), (37, true, 9), (38, true, 18), (40, true, 58), (42, true, 20), (43, true, 9), (44, true, 25), (45, true, 10), (46, true, 25), (47, true, 40), (49, true, 13), (50, true, 25), (51, true, 9), (52, true, 9), (53, true, 9), (54, true, 36), (55, true, 2), (56, true, 18), (57, true, 2), (58, true, 27), (59, true, 45), (60, true, 36), (61, true, 9), (66, true, 36), (67, true, 25), (68, false, 186)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J37t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
