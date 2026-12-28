import ProofLab.Erdos1011N41S10A5L5R239J101T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R239J101t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(1398, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(1398, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R239J101t3_sparse0)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 3), (4, true, 3), (5, true, 3), (7, true, 3), (8, true, 6), (9, true, 6), (10, true, 6), (11, true, 6), (12, true, 6), (13, true, 3), (14, true, 6), (15, true, 2), (16, true, 10), (17, true, 6), (18, true, 6), (19, true, 6), (20, true, 6), (21, true, 12), (22, true, 18), (23, true, 66), (25, true, 12), (27, true, 12), (28, true, 12), (30, true, 12), (32, true, 12), (33, true, 6), (34, true, 6), (35, true, 2), (36, true, 14), (37, true, 6), (38, true, 2), (41, true, 12), (43, true, 12), (44, true, 12), (45, true, 12), (47, true, 12), (48, true, 12), (53, true, 6), (54, true, 6), (55, true, 12), (57, true, 14), (58, true, 8), (59, true, 2), (60, true, 8), (61, true, 14), (62, true, 2), (63, true, 2), (64, true, 2), (65, true, 6), (67, true, 3), (68, true, 3), (69, true, 3), (70, true, 6), (71, false, 18), (73, false, 66)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R239J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R239J101t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(1398, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(1398, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R239J101t3_sparse0)
    (cert := [(0, true, 18), (2, true, 9), (3, true, 18), (4, true, 9), (5, true, 9), (6, true, 18), (7, true, 9), (8, true, 18), (9, true, 18), (10, true, 18), (11, true, 18), (12, true, 18), (13, true, 9), (15, true, 2), (16, true, 16), (17, true, 15), (19, true, 3), (20, true, 12), (21, true, 18), (22, true, 57), (24, true, 18), (25, true, 18), (26, true, 15), (29, true, 15), (30, true, 14), (31, true, 4), (32, true, 18), (33, true, 18), (35, true, 4), (36, true, 20), (37, true, 6), (38, true, 6), (39, true, 3), (40, true, 12), (42, true, 15), (44, true, 15), (46, true, 15), (47, true, 15), (49, true, 3), (50, true, 3), (51, true, 9), (52, true, 6), (54, true, 9), (55, true, 16), (56, true, 2), (57, true, 20), (58, true, 14), (59, true, 2), (60, true, 2), (61, true, 20), (65, true, 6), (66, true, 3), (67, true, 9), (68, true, 9), (69, true, 9), (70, true, 18), (71, false, 57), (73, true, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R239J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
