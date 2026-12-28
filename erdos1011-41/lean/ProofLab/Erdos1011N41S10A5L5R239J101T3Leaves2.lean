import ProofLab.Erdos1011N41S10A5L5R239J101T3Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R239J101t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(1398, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(1398, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R239J101t3_sparse2)
    (cert := [(0, true, 18), (1, true, 18), (2, true, 9), (5, true, 9), (6, true, 9), (8, true, 9), (9, true, 18), (10, true, 18), (11, true, 18), (13, true, 18), (14, true, 18), (15, true, 9), (17, true, 18), (19, true, 15), (22, true, 15), (24, true, 6), (25, true, 12), (26, true, 39), (29, true, 18), (30, true, 18), (31, true, 18), (32, true, 15), (35, true, 15), (36, true, 18), (38, true, 2), (39, true, 16), (40, true, 18), (42, true, 2), (43, true, 20), (44, true, 14), (46, true, 15), (49, true, 15), (50, true, 3), (51, true, 12), (53, true, 3), (55, true, 12), (57, true, 15), (60, true, 9), (61, true, 6), (62, true, 3), (63, true, 9), (64, true, 3), (65, true, 8), (66, true, 6), (67, true, 4), (68, true, 2), (69, true, 20), (71, true, 14), (72, true, 2), (73, true, 20), (75, true, 6), (76, true, 3), (77, true, 9), (78, true, 9), (80, true, 9), (81, true, 18), (82, false, 39), (84, true, 18), (85, true, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R239J101t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R239J101t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R239J101t3_sparse2)
    (cert := [(2, true, 18), (3, true, 18), (4, true, 36), (5, true, 18), (6, true, 18), (7, true, 36), (8, true, 18), (9, true, 18), (10, true, 36), (11, true, 36), (12, true, 18), (13, true, 36), (14, true, 36), (15, true, 18), (16, true, 18), (17, true, 16), (18, true, 38), (20, true, 18), (21, true, 36), (22, true, 18), (23, true, 36), (25, true, 54), (27, true, 36), (28, true, 360), (31, true, 54), (33, true, 54), (34, true, 54), (36, true, 24), (37, true, 30), (38, true, 46), (39, true, 8), (40, true, 36), (41, true, 18), (42, true, 8), (43, true, 62), (44, true, 24), (45, true, 14), (47, true, 54), (48, true, 54), (52, true, 54), (54, true, 54), (56, true, 36), (58, true, 18), (59, true, 54), (63, true, 18), (64, true, 36), (67, true, 54), (68, true, 38), (70, true, 8), (71, true, 62), (72, true, 26), (73, true, 62), (74, true, 18), (75, true, 27), (78, true, 18), (79, true, 18), (80, true, 18), (81, true, 36), (82, true, 36), (83, false, 360)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R239J101t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
