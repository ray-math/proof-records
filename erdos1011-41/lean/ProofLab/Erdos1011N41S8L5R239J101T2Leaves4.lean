import ProofLab.Erdos1011N41S8L5R239J101T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R239J101t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 2 ++ [⟨[(172, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 2 ++ [⟨[(172, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R239J101t2_sparse4)
    (cert := [(0, true, 3), (3, true, 2), (4, true, 2), (7, true, 2), (8, true, 1), (10, true, 3), (13, true, 1), (17, true, 2), (20, true, 1), (22, true, 2), (24, true, 2), (27, true, 2), (28, true, 3), (29, true, 2), (30, true, 2), (31, true, 1), (33, true, 2), (34, true, 1), (35, true, 1), (36, true, 1), (37, true, 1), (39, true, 1), (44, true, 1), (47, true, 1), (49, true, 1), (59, true, 2), (60, true, 1), (62, true, 1), (63, true, 1), (68, true, 2), (69, true, 1), (70, true, 3), (71, true, 3), (72, true, 1), (73, true, 3), (74, true, 3), (75, true, 2), (76, true, 1), (78, false, 3), (79, true, 3), (80, true, 2), (81, true, 2), (82, true, 2), (83, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R239J101t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R239J101t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 2 ++ [⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 2 ++ [⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R239J101t2_sparse4)
    (cert := [(0, true, 102), (1, true, 102), (2, true, 45), (3, true, 45), (4, true, 45), (5, true, 45), (6, true, 23), (7, true, 68), (9, true, 57), (11, true, 414), (12, true, 30), (14, true, 307), (15, true, 27), (16, true, 27), (18, true, 68), (19, true, 342), (21, true, 57), (22, true, 27), (23, true, 27), (25, true, 95), (26, true, 506), (32, true, 57), (33, true, 68), (34, true, 34), (35, true, 34), (36, true, 57), (38, true, 57), (40, true, 57), (41, true, 27), (42, true, 27), (43, true, 27), (45, true, 30), (46, true, 57), (48, true, 15), (50, true, 15), (51, true, 27), (52, true, 27), (53, true, 27), (54, true, 18), (55, true, 9), (56, true, 18), (57, true, 9), (58, true, 95), (60, true, 57), (61, true, 57), (64, true, 57), (65, true, 27), (66, true, 27), (67, true, 95), (69, true, 34), (70, true, 102), (71, true, 75), (72, true, 102), (73, true, 75), (74, true, 349), (75, true, 45), (76, true, 30), (77, true, 27), (78, true, 414), (79, false, 307), (80, false, 506), (81, false, 342)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R239J101t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
