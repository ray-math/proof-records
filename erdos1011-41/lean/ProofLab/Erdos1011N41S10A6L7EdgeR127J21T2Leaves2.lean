import ProofLab.Erdos1011N41S10A6L7EdgeR127J21T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R127J21t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 127 21 2 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 127 21 2 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R127J21t2_sparse2)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (6, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 4), (14, true, 2), (15, true, 2), (16, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (25, true, 2), (26, true, 2), (27, true, 34), (33, true, 6), (41, true, 6), (44, true, 2), (45, true, 2), (46, true, 2), (47, true, 2), (48, true, 2), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 2), (54, true, 6), (58, true, 6), (60, true, 12), (61, true, 2), (62, true, 2), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 2), (68, true, 3), (69, true, 2), (71, true, 2), (72, true, 2), (75, false, 34)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R127J21t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R127J21t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 127 21 2 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 127 21 2 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R127J21t2_sparse2)
    (cert := [(4, true, 8), (5, true, 8), (7, true, 8), (8, true, 8), (9, true, 8), (10, true, 8), (11, true, 8), (12, true, 8), (13, true, 12), (14, true, 8), (15, true, 120), (16, true, 8), (17, true, 1), (18, true, 1), (19, true, 20), (23, true, 1), (24, true, 1), (25, true, 8), (26, true, 120), (28, true, 8), (29, true, 112), (30, true, 1), (31, true, 1), (32, true, 20), (34, true, 1), (35, true, 1), (36, true, 1), (37, true, 1), (38, true, 8), (39, true, 8), (40, true, 4), (42, true, 1), (43, true, 1), (44, true, 7), (45, true, 8), (46, true, 6), (47, true, 20), (50, true, 7), (51, true, 8), (52, true, 6), (53, true, 20), (55, true, 8), (56, true, 8), (57, true, 4), (59, true, 40), (61, true, 8), (62, true, 6), (63, true, 7), (64, true, 8), (65, true, 6), (66, true, 7), (67, true, 1), (68, true, 9), (70, true, 8), (71, true, 8), (72, true, 120), (75, true, 8), (76, false, 112)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R127J21t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
