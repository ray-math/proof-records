import ProofLab.Erdos1011N41S8L5R239J101T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R239J101t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 2 ++ [⟨[(172, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 2 ++ [⟨[(172, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R239J101t2_sparse1)
    (cert := [(0, true, 823), (1, true, 239), (2, true, 825), (3, true, 747), (4, true, 510), (5, true, 281), (6, true, 747), (8, true, 522), (9, true, 283), (10, true, 223), (11, true, 20), (12, true, 3015), (13, true, 225), (15, true, 223), (16, true, 78), (17, true, 58), (18, true, 522), (19, true, 58), (20, true, 283), (21, true, 281), (23, true, 78), (24, true, 522), (25, true, 3161), (27, true, 972), (28, true, 225), (30, true, 299), (31, true, 522), (32, true, 223), (33, true, 299), (34, true, 2), (35, true, 580), (36, true, 225), (37, true, 18), (38, true, 225), (39, true, 241), (42, true, 524), (44, true, 241), (46, true, 2), (47, true, 20), (48, true, 2), (49, true, 225), (50, true, 76), (51, true, 225), (52, true, 299), (53, true, 524), (56, true, 299), (57, true, 2), (58, true, 78), (59, true, 2), (60, true, 225), (61, true, 76), (62, true, 747), (65, true, 299), (66, true, 524), (67, true, 299), (68, true, 2), (69, true, 78), (70, true, 6), (72, true, 518), (73, true, 261), (74, true, 765), (75, true, 823), (76, true, 990), (77, true, 1048), (78, true, 468), (79, true, 522), (80, true, 2), (81, true, 18), (82, true, 58), (83, true, 223), (84, true, 225), (85, false, 3015), (86, true, 972), (87, false, 3161), (88, true, 580)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R239J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R239J101t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 2 ++ [⟨[(172, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 2 ++ [⟨[(172, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R239J101t2_sparse1)
    (cert := [(0, true, 27), (2, true, 17), (3, true, 17), (4, true, 17), (5, true, 17), (6, true, 53), (7, true, 1), (8, true, 18), (10, true, 10), (12, true, 99), (14, true, 7), (15, true, 3), (18, true, 18), (21, true, 10), (22, true, 36), (24, true, 18), (26, true, 17), (27, true, 27), (29, true, 10), (31, true, 18), (32, true, 9), (33, true, 9), (40, true, 10), (41, true, 7), (43, true, 3), (44, true, 7), (45, true, 3), (52, true, 10), (54, true, 10), (55, true, 10), (63, true, 1), (64, true, 17), (65, true, 10), (66, true, 10), (67, true, 10), (71, true, 18), (73, true, 9), (74, true, 27), (75, true, 27), (76, true, 27), (77, true, 27), (78, true, 45), (79, true, 17), (83, true, 10), (85, false, 99), (86, true, 27), (87, true, 17), (88, false, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R239J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
