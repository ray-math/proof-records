import ProofLab.Erdos1011N41S8L5R125J101T3Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J101t3_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 3 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 3 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J101t3_sparse4)
    (cert := [(0, true, 56), (1, true, 72), (2, true, 54), (3, true, 54), (4, true, 54), (5, true, 18), (6, true, 2), (7, true, 18), (9, true, 2), (10, true, 72), (11, true, 54), (14, true, 18), (16, true, 2), (17, true, 458), (18, true, 18), (19, true, 54), (21, true, 2), (22, true, 18), (23, true, 18), (24, true, 54), (25, true, 2), (26, true, 74), (27, true, 2), (28, true, 18), (29, true, 72), (30, true, 2), (32, true, 20), (34, true, 2), (35, true, 54), (36, true, 18), (37, true, 72), (38, true, 2), (40, true, 20), (41, true, 2), (43, true, 72), (44, true, 12), (45, true, 42), (47, true, 18), (48, true, 36), (49, true, 126), (50, true, 2), (53, true, 74), (55, true, 10), (56, true, 46), (57, true, 40), (59, true, 14), (60, true, 36), (61, true, 18), (63, true, 27), (64, true, 56), (65, true, 56), (66, true, 20), (67, true, 74), (68, true, 74), (69, true, 54), (70, true, 2), (71, true, 18), (72, false, 458), (73, true, 72), (76, true, 54)])
    (bcert := [(238, false, 72), (246, false, 30)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J101t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J101t3_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 3 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 3 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J101t3_sparse4)
    (cert := [(0, true, 20), (1, true, 18), (3, true, 18), (4, true, 18), (6, true, 2), (8, true, 2), (10, true, 18), (11, true, 18), (12, true, 18), (13, true, 18), (15, true, 2), (17, true, 80), (19, true, 18), (20, true, 2), (24, true, 18), (25, true, 2), (26, true, 20), (27, true, 2), (29, true, 18), (30, true, 2), (31, true, 2), (33, true, 2), (37, true, 18), (39, true, 2), (40, true, 2), (42, true, 2), (43, true, 18), (45, true, 4), (46, true, 14), (47, true, 18), (49, true, 36), (51, true, 2), (52, true, 14), (53, true, 6), (54, true, 8), (55, true, 12), (57, true, 4), (58, true, 14), (61, true, 4), (62, true, 14), (63, true, 9), (64, true, 20), (65, true, 20), (66, true, 2), (67, true, 20), (68, true, 20), (69, true, 18), (70, true, 2), (72, false, 80), (73, true, 18), (74, true, 36)])
    (bcert := [(238, false, 36), (246, false, 12)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J101t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
