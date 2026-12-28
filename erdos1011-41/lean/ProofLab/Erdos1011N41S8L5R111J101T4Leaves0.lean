import ProofLab.Erdos1011N41S8L5R111J101T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J101t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 101 4 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 101 4 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J101t4_sparse0)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 2), (4, true, 2), (5, true, 16), (6, true, 4), (7, true, 4), (8, true, 4), (14, true, 12), (17, true, 2), (21, true, 2), (23, true, 4), (25, true, 4), (27, true, 4), (32, true, 4), (34, true, 2), (39, true, 2), (42, true, 2), (47, true, 2), (49, true, 2), (50, true, 2), (52, true, 2), (53, true, 2), (54, true, 2), (56, true, 2), (60, true, 2), (63, true, 2), (65, true, 6), (68, true, 1), (69, true, 1), (71, true, 4), (72, true, 4), (73, true, 12), (74, true, 4), (75, true, 2), (78, false, 12)])
    (bcert := [(246, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J101t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 101 4 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 101 4 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J101t4_sparse0)
    (cert := [(0, true, 262), (3, true, 262), (5, true, 306), (6, true, 206), (8, true, 206), (9, true, 100), (10, true, 56), (11, true, 6), (12, true, 94), (13, true, 56), (15, true, 306), (16, true, 76), (18, true, 100), (19, true, 56), (20, true, 76), (22, true, 1604), (23, true, 206), (24, true, 100), (25, true, 206), (26, true, 56), (27, true, 44), (28, true, 62), (29, true, 100), (30, true, 56), (31, true, 94), (32, true, 262), (33, true, 100), (34, true, 176), (35, true, 56), (36, true, 156), (37, true, 56), (38, true, 76), (40, true, 100), (41, true, 176), (43, true, 56), (44, true, 156), (45, true, 56), (46, true, 76), (48, true, 176), (50, true, 54), (51, true, 22), (52, true, 382), (55, true, 56), (57, true, 232), (58, true, 18), (59, true, 38), (61, true, 76), (62, true, 76), (64, true, 24), (66, true, 52), (67, true, 206), (68, true, 38), (69, true, 65), (70, true, 262), (71, true, 262), (72, true, 286), (73, true, 362), (74, true, 362), (75, true, 206), (76, true, 56), (77, true, 100), (78, true, 306), (79, false, 1604)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
