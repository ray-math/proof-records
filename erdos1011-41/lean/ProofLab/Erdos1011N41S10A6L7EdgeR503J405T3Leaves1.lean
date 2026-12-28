import ProofLab.Erdos1011N41S10A6L7EdgeR503J405T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R503J405t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 ++ [⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 ++ [⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse1)
    (cert := [(0, true, 10), (1, true, 10), (4, true, 5), (5, true, 10), (8, true, 5), (10, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 10), (19, true, 5), (20, true, 5), (21, true, 5), (22, true, 10), (23, true, 10), (24, true, 5), (26, true, 6), (27, true, 6), (28, true, 3), (29, true, 55), (31, true, 5), (32, true, 6), (33, true, 3), (34, true, 6), (35, true, 1), (36, true, 11), (38, true, 5), (39, true, 5), (40, true, 5), (41, true, 5), (42, true, 10), (43, true, 10), (44, true, 10), (45, true, 10), (46, true, 5), (47, true, 5), (48, true, 10), (49, true, 10), (50, true, 20), (51, true, 5), (52, true, 5), (53, true, 5), (54, true, 5), (56, true, 10), (57, true, 5), (58, true, 10), (59, true, 10), (61, true, 5), (63, true, 10), (65, false, 55)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R503J405t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 ++ [⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 ++ [⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse1)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 1), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 1), (20, true, 1), (21, true, 1), (23, true, 2), (24, true, 1), (25, true, 2), (26, true, 1), (27, true, 1), (28, true, 1), (30, true, 3), (34, true, 3), (37, true, 2), (38, true, 1), (39, true, 1), (40, true, 1), (41, true, 1), (42, true, 2), (50, true, 2), (55, true, 1), (59, true, 2), (60, true, 2), (61, true, 2), (63, true, 2), (64, true, 2), (66, false, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
