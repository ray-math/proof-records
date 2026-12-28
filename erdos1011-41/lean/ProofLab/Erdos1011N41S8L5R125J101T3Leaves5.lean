import ProofLab.Erdos1011N41S8L5R125J101T3Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J101t3_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J101t3_sparse5)
    (cert := [(0, true, 8), (1, true, 24), (2, true, 6), (3, true, 6), (4, true, 6), (5, true, 6), (6, true, 2), (8, true, 2), (9, true, 18), (11, true, 6), (13, true, 2), (14, true, 6), (15, true, 38), (16, true, 6), (17, true, 2), (18, true, 2), (19, true, 6), (20, true, 8), (21, true, 2), (22, true, 6), (23, true, 2), (24, true, 2), (26, true, 2), (27, true, 6), (28, true, 2), (31, true, 2), (32, true, 2), (34, true, 6), (35, true, 2), (36, true, 4), (37, true, 6), (38, true, 12), (39, true, 6), (40, true, 2), (41, true, 4), (43, true, 2), (47, true, 8), (48, true, 8), (49, true, 3), (50, true, 8), (51, true, 8), (52, true, 2), (53, true, 26), (54, true, 8), (55, true, 6), (56, true, 2), (57, true, 6), (58, false, 38), (59, false, 18)])
    (bcert := [(238, false, 8), (246, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J101t3_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J101t3_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J101t3_sparse5)
    (cert := [(0, true, 20), (1, true, 18), (2, true, 18), (4, true, 18), (5, true, 18), (6, true, 2), (7, true, 2), (10, true, 18), (11, true, 18), (12, true, 2), (14, true, 18), (15, true, 98), (16, true, 18), (17, true, 2), (18, true, 2), (19, true, 18), (20, true, 20), (21, true, 2), (22, true, 18), (23, true, 2), (25, true, 2), (26, true, 2), (27, true, 18), (29, true, 2), (30, true, 2), (32, true, 2), (33, true, 4), (34, true, 14), (35, true, 8), (36, true, 10), (37, true, 18), (38, true, 36), (39, true, 18), (42, true, 18), (44, true, 2), (45, true, 16), (46, true, 4), (48, true, 20), (49, true, 9), (50, true, 20), (51, true, 20), (52, true, 2), (53, true, 20), (54, true, 20), (55, true, 18), (56, true, 2), (57, true, 18), (58, false, 98), (59, true, 18)])
    (bcert := [(238, false, 32), (246, false, 16)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J101t3_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
