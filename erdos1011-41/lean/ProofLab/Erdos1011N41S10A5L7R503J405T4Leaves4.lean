import ProofLab.Erdos1011N41S10A5L7R503J405T4Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R503J405t4_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 4 ++ [⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 4 ++ [⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R503J405t4_sparse4)
    (cert := [(1, true, 5), (3, true, 5), (4, true, 5), (5, true, 5), (7, true, 5), (8, true, 5), (9, true, 5), (10, true, 5), (12, true, 15), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 5), (18, true, 5), (20, true, 5), (21, true, 5), (22, true, 80), (24, true, 10), (25, true, 9), (26, true, 13), (27, true, 8), (28, true, 10), (29, true, 15), (31, true, 15), (32, true, 20), (33, true, 15), (34, true, 25), (35, true, 10), (37, true, 26), (38, true, 4), (39, true, 9), (40, true, 14), (41, true, 11), (42, true, 4), (43, true, 20), (46, true, 20), (48, true, 20), (51, true, 5), (52, true, 5), (53, true, 5), (54, true, 5), (55, true, 20), (58, true, 5), (59, true, 5), (60, true, 5), (61, true, 5), (62, true, 10), (66, true, 5), (67, true, 5), (69, true, 5), (71, false, 80)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R503J405t4_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R503J405t4_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 4 ++ [⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 4 ++ [⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R503J405t4_sparse4)
    (cert := [(0, true, 20), (1, true, 20), (2, true, 20), (3, true, 20), (4, true, 20), (6, true, 20), (7, true, 20), (8, true, 20), (9, true, 20), (10, true, 20), (11, true, 5), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 5), (17, true, 5), (18, true, 5), (19, true, 5), (23, true, 25), (24, true, 10), (25, true, 12), (26, true, 12), (27, true, 6), (28, true, 10), (29, true, 12), (30, true, 6), (31, true, 12), (32, true, 2), (34, true, 22), (35, true, 10), (36, true, 10), (37, true, 10), (38, true, 10), (40, true, 20), (44, true, 5), (45, true, 15), (47, true, 20), (49, true, 5), (50, true, 15), (53, true, 20), (56, true, 10), (57, true, 10), (60, true, 20), (62, true, 10), (63, true, 5), (64, true, 25), (65, true, 5), (66, true, 25), (67, true, 25), (68, true, 25), (69, true, 20), (71, true, 25)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R503J405t4_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
