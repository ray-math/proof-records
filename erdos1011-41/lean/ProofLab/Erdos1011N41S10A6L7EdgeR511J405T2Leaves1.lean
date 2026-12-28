import ProofLab.Erdos1011N41S10A6L7EdgeR511J405T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R511J405t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 ++ [⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 ++ [⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse1)
    (cert := [(11, true, 70), (17, true, 70), (18, true, 70), (19, true, 42), (20, true, 28), (22, true, 70), (23, true, 14), (24, true, 28), (25, true, 28), (26, true, 70), (27, true, 98), (28, true, 56), (29, true, 84), (30, true, 28), (31, true, 210), (34, true, 70), (36, true, 70), (41, true, 70), (47, true, 5), (48, true, 5), (49, true, 5), (50, true, 5), (51, true, 5), (52, true, 5), (53, true, 5), (54, true, 5), (55, true, 5), (56, true, 5), (57, true, 5), (58, true, 5), (59, true, 5), (60, true, 5), (61, true, 5), (62, true, 5), (66, true, 35), (72, false, 280)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R511J405t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 ++ [⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 ++ [⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse1)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 10), (19, true, 6), (20, true, 4), (21, true, 60), (22, true, 10), (23, true, 9), (25, true, 1), (26, true, 10), (27, true, 1), (28, true, 8), (29, true, 2), (30, true, 1), (32, true, 10), (33, true, 7), (34, true, 3), (35, true, 10), (37, true, 3), (38, true, 6), (39, true, 4), (40, true, 3), (42, true, 10), (43, true, 10), (44, true, 10), (45, true, 10), (46, true, 10), (59, true, 20), (63, true, 10), (64, true, 10), (65, true, 5), (67, true, 10), (68, true, 10), (70, true, 10), (73, false, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
