import ProofLab.Erdos1011N41S8L5R111J37T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J37t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J37t3_sparse0)
    (cert := [(0, true, 4), (1, true, 4), (4, true, 32), (6, true, 60), (7, true, 32), (8, true, 14), (9, true, 8), (10, true, 22), (11, true, 18), (12, true, 20), (13, true, 16), (14, true, 8), (15, true, 20), (16, true, 4), (17, true, 12), (19, true, 8), (20, true, 18), (21, true, 28), (22, true, 110), (23, true, 16), (24, true, 8), (25, true, 24), (26, true, 8), (27, true, 264), (28, true, 14), (29, true, 96), (31, true, 36), (32, true, 18), (33, true, 8), (34, true, 6), (35, true, 26), (36, true, 24), (37, true, 20), (38, true, 36), (39, true, 20), (40, true, 74), (41, true, 8), (43, true, 24), (44, true, 8), (45, true, 4), (46, true, 16), (47, true, 58), (50, true, 18), (51, true, 16), (52, true, 8), (53, true, 34), (55, true, 22), (56, true, 36), (58, true, 16), (59, true, 54), (60, true, 8), (61, true, 24), (62, true, 8), (63, true, 38), (64, true, 18), (66, true, 1), (67, true, 24), (68, true, 40), (69, true, 16), (70, true, 8), (71, true, 16), (72, false, 28), (74, false, 16), (75, false, 110), (76, false, 264), (77, false, 96)])
    (bcert := [(230, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J37t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J37t3_sparse0)
    (cert := [(0, true, 17), (1, true, 9), (2, true, 13), (3, true, 10), (4, true, 17), (5, true, 8), (6, true, 20), (7, true, 17), (9, true, 14), (11, true, 7), (13, true, 3), (14, true, 3), (16, true, 3), (18, true, 1), (19, true, 2), (20, true, 7), (21, true, 3), (22, true, 25), (23, true, 3), (24, true, 3), (25, true, 6), (26, true, 3), (27, true, 63), (28, true, 7), (30, true, 14), (31, true, 3), (32, true, 7), (33, true, 3), (34, true, 10), (36, true, 11), (38, true, 3), (40, true, 17), (42, true, 3), (43, true, 6), (44, true, 3), (48, true, 3), (49, true, 11), (50, true, 7), (51, true, 3), (52, true, 3), (53, true, 13), (54, true, 6), (55, true, 2), (56, true, 3), (57, true, 11), (58, true, 3), (59, true, 10), (60, true, 3), (61, true, 6), (62, true, 3), (63, true, 7), (65, true, 7), (67, true, 17), (68, true, 20), (69, true, 14), (70, true, 3), (71, true, 3), (72, false, 3), (74, false, 3), (75, false, 25), (76, false, 63), (77, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
