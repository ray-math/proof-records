import ProofLab.Erdos1011N41S8L5R111J37T3Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J37t3_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J37t3_sparse3)
    (cert := [(0, true, 14), (2, true, 2), (4, true, 2), (5, true, 16), (6, true, 16), (7, true, 14), (8, true, 7), (9, true, 14), (10, true, 7), (12, true, 2), (15, true, 2), (17, true, 7), (21, true, 2), (23, true, 2), (26, true, 7), (28, true, 7), (29, true, 2), (30, true, 7), (31, true, 5), (32, true, 9), (35, true, 14), (36, true, 2), (37, true, 13), (39, true, 14), (42, true, 2), (46, true, 9), (47, true, 2), (48, true, 3), (49, true, 7), (50, true, 2), (51, true, 2), (52, true, 7), (53, true, 7), (54, true, 7), (56, true, 14), (57, true, 2), (59, true, 6), (60, true, 3), (62, true, 2), (66, true, 7), (68, true, 7), (69, true, 14), (70, true, 16), (71, true, 14), (73, true, 2), (75, false, 2), (76, false, 2), (81, true, 29)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J37t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J37t3_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J37t3_sparse3)
    (cert := [(0, true, 19), (1, true, 8), (2, true, 3), (3, true, 2), (4, true, 10), (5, true, 19), (6, true, 18), (7, true, 8), (8, true, 9), (9, true, 17), (10, true, 9), (11, true, 1), (13, true, 1), (14, true, 1), (16, true, 1), (17, true, 9), (18, true, 23), (19, true, 5), (20, true, 1), (22, true, 1), (23, true, 1), (24, true, 1), (25, true, 1), (26, true, 9), (27, true, 1), (28, true, 9), (29, true, 1), (30, true, 6), (31, true, 9), (32, true, 12), (33, true, 1), (34, true, 1), (35, true, 1), (38, true, 1), (39, true, 17), (40, true, 2), (41, true, 1), (42, true, 1), (43, true, 1), (44, true, 1), (45, true, 1), (46, true, 6), (48, true, 13), (49, true, 9), (51, true, 1), (52, true, 10), (53, true, 7), (54, true, 10), (55, true, 3), (56, true, 15), (58, true, 1), (59, true, 10), (61, true, 1), (62, true, 1), (63, true, 1), (64, true, 1), (65, true, 10), (67, true, 1), (68, true, 8), (69, true, 16), (70, true, 18), (71, true, 16), (72, true, 1), (76, false, 5), (77, true, 23)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J37t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
