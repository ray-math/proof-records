import ProofLab.Erdos1011N41S8L5R239J101T2Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R239J101t2_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 2 ++ [⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 2 ++ [⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R239J101t2_sparse6)
    (cert := [(0, true, 64), (3, true, 55), (4, true, 51), (5, true, 51), (6, true, 51), (8, true, 11), (9, true, 60), (11, true, 9), (13, true, 4), (14, true, 51), (16, true, 9), (17, true, 73), (19, true, 4), (20, true, 62), (25, true, 9), (26, true, 4), (28, true, 62), (30, true, 51), (32, true, 13), (34, true, 62), (36, true, 60), (37, true, 2), (39, true, 4), (42, true, 13), (43, true, 13), (45, true, 13), (46, true, 4), (48, true, 4), (50, true, 13), (51, true, 13), (53, true, 13), (54, true, 4), (56, true, 4), (58, true, 38), (59, true, 24), (61, true, 13), (62, true, 12), (64, true, 1), (65, true, 13), (67, true, 4), (68, true, 62), (71, true, 31), (72, true, 2), (73, true, 64), (74, true, 64), (75, true, 64), (76, true, 64), (77, true, 51), (78, true, 4), (79, true, 9), (81, true, 51), (82, false, 73), (83, true, 51)])
    (bcert := [(118, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R239J101t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R239J101t2_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 2 ++ [⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 2 ++ [⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R239J101t2_sparse6)
    (cert := [(0, true, 6), (1, true, 9), (2, true, 1), (3, true, 7), (4, true, 7), (5, true, 4), (6, true, 3), (7, true, 2), (9, true, 4), (10, true, 3), (12, true, 2), (14, true, 19), (15, true, 3), (16, true, 2), (18, true, 7), (21, true, 4), (22, true, 15), (23, true, 3), (24, true, 2), (27, true, 4), (29, true, 48), (31, true, 3), (33, true, 2), (34, true, 4), (35, true, 2), (37, true, 2), (38, true, 3), (40, true, 3), (41, true, 2), (44, true, 5), (45, true, 2), (47, true, 3), (49, true, 3), (50, true, 2), (52, true, 5), (53, true, 2), (55, true, 3), (57, true, 7), (60, true, 2), (63, true, 5), (66, true, 2), (69, true, 2), (70, true, 2), (71, true, 2), (72, true, 6), (73, true, 6), (74, true, 9), (75, true, 9), (76, true, 20), (77, true, 4), (79, true, 2), (80, true, 3), (81, true, 19), (82, true, 7), (83, false, 15), (84, false, 48)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R239J101t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
