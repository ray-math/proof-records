import ProofLab.Erdos1011N41S10A5L5R239J101T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R239J101t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(1398, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(1398, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R239J101t3_sparse1)
    (cert := [(0, true, 18), (2, true, 9), (3, true, 18), (4, true, 9), (5, true, 9), (6, true, 18), (7, true, 9), (8, true, 18), (9, true, 18), (10, true, 18), (11, true, 18), (12, true, 18), (13, true, 18), (14, true, 18), (15, true, 9), (17, true, 2), (18, true, 16), (19, true, 12), (22, true, 12), (24, true, 18), (25, true, 42), (27, true, 36), (28, true, 18), (29, true, 12), (32, true, 6), (33, true, 6), (35, true, 14), (36, true, 4), (38, true, 18), (40, true, 18), (41, true, 4), (42, true, 20), (43, true, 6), (44, true, 6), (45, true, 6), (46, true, 6), (49, true, 12), (50, true, 12), (53, true, 12), (54, true, 12), (56, true, 6), (57, true, 6), (58, true, 6), (60, true, 6), (62, true, 16), (63, true, 2), (64, true, 20), (65, true, 14), (67, true, 2), (69, true, 2), (71, true, 20), (73, true, 3), (74, true, 6), (75, true, 9), (76, true, 9), (77, true, 9), (78, true, 18), (79, false, 42), (81, false, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R239J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R239J101t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(1398, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(1398, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R239J101t3_sparse1)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 3), (4, true, 3), (5, true, 3), (7, true, 3), (8, true, 6), (9, true, 6), (10, true, 6), (13, true, 6), (14, true, 6), (15, true, 3), (16, true, 6), (18, true, 12), (19, true, 6), (20, true, 6), (21, true, 6), (22, true, 6), (23, true, 4), (24, true, 8), (25, true, 6), (26, true, 78), (28, true, 12), (30, true, 12), (31, true, 12), (34, true, 12), (37, true, 2), (38, true, 10), (39, true, 6), (40, true, 6), (42, true, 14), (43, true, 10), (47, true, 12), (48, true, 12), (51, true, 12), (52, true, 12), (54, true, 12), (55, true, 12), (59, true, 6), (60, true, 6), (61, true, 6), (62, true, 6), (64, true, 2), (66, true, 14), (68, true, 8), (69, true, 8), (70, true, 2), (71, true, 14), (72, true, 4), (73, true, 6), (75, true, 3), (76, true, 3), (77, true, 3), (78, true, 6), (79, false, 6), (82, false, 78)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R239J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
