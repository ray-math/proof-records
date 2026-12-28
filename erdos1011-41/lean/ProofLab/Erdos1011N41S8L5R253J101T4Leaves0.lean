import ProofLab.Erdos1011N41S8L5R253J101T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R253J101t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 253 101 4 ++ [⟨[(172, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 253 101 4 ++ [⟨[(172, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R253J101t4_sparse0)
    (cert := [(0, true, 17), (1, true, 7), (2, true, 4), (3, true, 7), (4, true, 8), (5, true, 10), (6, true, 14), (7, true, 1), (8, true, 6), (9, true, 2), (11, true, 3), (12, true, 61), (14, true, 1), (15, true, 8), (16, true, 3), (17, true, 14), (19, true, 1), (20, true, 8), (21, true, 3), (22, true, 14), (23, true, 1), (24, true, 5), (25, true, 3), (26, true, 4), (27, true, 10), (29, true, 14), (30, true, 3), (31, true, 63), (34, true, 1), (36, true, 1), (38, true, 8), (40, true, 9), (42, true, 8), (44, true, 3), (46, true, 3), (48, true, 3), (49, true, 1), (50, true, 1), (51, true, 8), (53, true, 9), (54, true, 8), (55, true, 3), (57, true, 3), (58, true, 3), (60, true, 1), (62, true, 15), (64, true, 8), (66, true, 9), (68, true, 8), (69, true, 3), (72, true, 3), (74, true, 3), (76, true, 7), (77, true, 3), (78, true, 17), (79, true, 18), (80, true, 18), (81, true, 18), (82, true, 6), (83, true, 3), (84, true, 8), (85, true, 1), (86, false, 61), (87, false, 63)])
    (bcert := [(110, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R253J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R253J101t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 253 101 4 ++ [⟨[(172, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 253 101 4 ++ [⟨[(172, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R253J101t4_sparse0)
    (cert := [(0, true, 228), (1, true, 154), (2, true, 115), (3, true, 154), (4, true, 52), (5, true, 193), (6, true, 189), (7, true, 2), (8, true, 37), (10, true, 39), (12, true, 232), (13, true, 2), (15, true, 37), (16, true, 39), (17, true, 204), (18, true, 2), (20, true, 37), (21, true, 39), (22, true, 204), (23, true, 2), (24, true, 37), (26, true, 11), (27, true, 193), (28, true, 15), (29, true, 189), (30, true, 39), (32, true, 152), (33, true, 2), (35, true, 2), (37, true, 37), (39, true, 39), (41, true, 37), (43, true, 39), (45, true, 39), (47, true, 39), (49, true, 2), (50, true, 2), (51, true, 37), (52, true, 39), (54, true, 37), (55, true, 39), (56, true, 35), (57, true, 4), (58, true, 39), (59, true, 2), (61, true, 142), (63, true, 64), (64, true, 37), (65, true, 31), (66, true, 8), (67, true, 37), (70, true, 39), (71, true, 39), (73, true, 33), (75, true, 6), (76, true, 102), (77, true, 24), (78, true, 228), (79, true, 230), (80, true, 230), (81, true, 230), (82, true, 152), (83, true, 39), (84, true, 37), (85, true, 2), (86, false, 232), (87, true, 152)])
    (bcert := [(110, false, 11), (118, false, 15)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R253J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
