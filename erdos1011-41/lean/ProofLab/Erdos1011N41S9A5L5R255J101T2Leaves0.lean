import ProofLab.Erdos1011N41S9A5L5R255J101T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R255J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R255J101t2_sparse0)
    (cert := [(2, true, 3), (3, true, 2), (5, true, 1), (7, true, 3), (9, true, 2), (10, true, 7), (11, true, 3), (12, true, 3), (13, true, 3), (14, true, 1), (15, true, 3), (17, true, 3), (18, true, 65), (20, true, 3), (22, true, 3), (23, true, 2), (24, true, 3), (25, true, 2), (26, true, 10), (28, true, 10), (30, true, 10), (33, true, 3), (34, true, 3), (35, true, 3), (36, true, 1), (37, true, 20), (39, true, 3), (40, true, 3), (43, true, 3), (44, true, 1), (45, true, 2), (46, true, 3), (47, true, 2), (48, true, 2), (49, true, 1), (50, true, 1), (51, true, 2), (52, true, 1), (53, true, 1), (54, true, 6), (57, true, 6), (59, true, 6), (62, true, 3), (64, true, 3), (65, true, 1), (66, true, 4), (69, true, 3), (70, false, 65)])
    (bcert := [(358, false, 3), (364, false, 3), (372, false, 3), (484, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R255J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R255J101t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R255J101t2_sparse0)
    (cert := [(0, true, 7), (1, true, 3), (2, true, 7), (3, true, 5), (4, true, 2), (6, true, 2), (7, true, 7), (8, true, 7), (9, true, 5), (10, true, 7), (12, true, 7), (13, true, 7), (15, true, 7), (16, true, 2), (19, true, 7), (20, true, 7), (21, true, 91), (22, true, 7), (23, true, 4), (24, true, 7), (25, true, 4), (27, true, 14), (29, true, 14), (31, true, 7), (32, true, 7), (33, true, 14), (38, true, 28), (39, true, 7), (41, true, 2), (42, true, 9), (46, true, 7), (47, true, 4), (48, true, 4), (49, true, 1), (50, true, 3), (51, true, 4), (52, true, 1), (53, true, 3), (55, true, 4), (56, true, 5), (58, true, 9), (60, true, 2), (61, true, 7), (62, true, 3), (63, true, 6), (65, true, 2), (66, true, 5), (67, true, 2), (68, true, 7), (69, true, 7), (70, true, 7), (71, false, 91)])
    (bcert := [(358, false, 2), (364, false, 2), (372, false, 2), (484, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R255J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
