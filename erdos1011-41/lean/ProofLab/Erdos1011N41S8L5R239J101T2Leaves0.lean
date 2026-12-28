import ProofLab.Erdos1011N41S8L5R239J101T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R239J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 2 ++ [⟨[(172, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 2 ++ [⟨[(172, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R239J101t2_sparse0)
    (cert := [(0, true, 40), (1, true, 36), (3, true, 30), (4, true, 24), (5, true, 18), (6, true, 36), (8, true, 30), (9, true, 40), (12, true, 46), (13, true, 30), (14, true, 10), (17, true, 6), (19, true, 110), (20, true, 10), (22, true, 6), (24, true, 10), (26, true, 6), (29, true, 312), (32, true, 30), (33, true, 10), (35, true, 90), (36, true, 40), (38, true, 96), (45, true, 10), (48, true, 6), (55, true, 10), (58, true, 6), (62, true, 2), (63, true, 28), (65, true, 40), (66, true, 30), (67, true, 36), (69, true, 10), (70, true, 20), (71, true, 15), (73, true, 36), (74, true, 36), (75, true, 30), (76, true, 30), (77, true, 46), (78, true, 30), (80, true, 10), (82, true, 6), (84, false, 110), (85, false, 372)])
    (bcert := [(102, false, 30), (108, false, 30), (110, false, 14), (118, false, 30), (228, false, 30), (236, false, 30), (244, false, 20)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R239J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R239J101t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 2 ++ [⟨[(172, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 2 ++ [⟨[(172, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R239J101t2_sparse0)
    (cert := [(0, true, 122), (2, true, 90), (6, true, 80), (7, true, 40), (9, true, 80), (10, true, 40), (11, true, 38), (13, true, 78), (14, true, 40), (15, true, 32), (16, true, 40), (17, true, 8), (18, true, 2), (19, true, 754), (20, true, 40), (21, true, 72), (22, true, 10), (23, true, 78), (24, true, 40), (25, true, 72), (26, true, 10), (27, true, 78), (28, true, 442), (30, true, 152), (31, true, 40), (34, true, 82), (36, true, 78), (37, true, 34), (39, true, 44), (40, true, 444), (41, true, 40), (42, true, 10), (43, true, 40), (44, true, 82), (46, true, 122), (47, true, 82), (49, true, 10), (50, true, 40), (51, true, 10), (52, true, 40), (53, true, 82), (54, true, 122), (56, true, 82), (57, true, 10), (59, true, 40), (60, true, 10), (61, true, 118), (64, true, 82), (65, true, 122), (66, true, 82), (68, true, 10), (70, true, 78), (72, true, 39), (73, true, 122), (74, true, 122), (75, true, 162), (76, true, 162), (77, true, 84), (78, true, 40), (79, true, 10), (81, true, 72), (83, true, 40), (84, false, 754), (85, true, 152), (86, false, 442), (87, false, 444)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R239J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
