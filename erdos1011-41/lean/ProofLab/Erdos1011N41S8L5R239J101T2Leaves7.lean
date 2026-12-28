import ProofLab.Erdos1011N41S8L5R239J101T2Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R239J101t2_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 2 ++ [⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 2 ++ [⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R239J101t2_sparse7)
    (cert := [(0, true, 120), (1, true, 27), (2, true, 112), (3, true, 54), (4, true, 131), (6, true, 112), (7, true, 112), (8, true, 112), (9, true, 8), (11, true, 19), (12, true, 112), (13, true, 8), (15, true, 72), (16, true, 19), (17, true, 56), (19, true, 8), (21, true, 19), (22, true, 8), (23, true, 48), (24, true, 131), (25, true, 465), (27, true, 112), (28, true, 8), (29, true, 168), (30, true, 120), (32, true, 243), (35, true, 8), (38, true, 19), (41, true, 8), (43, true, 19), (44, true, 85), (45, true, 27), (47, true, 64), (50, true, 20), (51, true, 55), (53, true, 112), (54, true, 56), (56, true, 131), (57, true, 75), (58, true, 112), (59, true, 112), (60, true, 139), (61, true, 112), (62, true, 8), (64, true, 19), (65, true, 112), (66, true, 72), (68, true, 131), (69, false, 577)])
    (bcert := [(102, false, 56), (108, false, 56), (118, false, 56), (228, false, 56), (244, false, 48)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R239J101t2_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R239J101t2_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 2 ++ [⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 2 ++ [⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R239J101t2_sparse7)
    (cert := [(0, true, 6), (1, true, 4), (4, true, 4), (5, true, 3), (8, true, 4), (10, true, 2), (12, true, 12), (14, true, 2), (15, true, 4), (17, true, 4), (18, true, 8), (20, true, 2), (22, true, 4), (24, true, 4), (26, true, 6), (28, true, 2), (30, true, 4), (31, true, 2), (33, true, 2), (34, true, 2), (36, true, 2), (37, true, 2), (39, true, 1), (40, true, 1), (41, true, 2), (42, true, 2), (44, true, 4), (46, true, 2), (48, true, 2), (49, true, 2), (52, true, 1), (53, true, 3), (55, true, 2), (56, true, 6), (57, true, 2), (58, true, 6), (59, true, 6), (60, true, 14), (61, true, 4), (63, true, 2), (65, true, 12), (66, true, 4), (67, false, 8), (68, true, 4), (69, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R239J101t2_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
