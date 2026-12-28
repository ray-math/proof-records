import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T5Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t5_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 5 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 5 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t5_sparse1)
    (cert := [(0, true, 2), (1, true, 2), (4, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (13, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 1), (23, true, 1), (24, true, 1), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 22), (30, true, 1), (33, true, 1), (34, true, 1), (35, true, 4), (38, true, 1), (39, true, 1), (40, true, 2), (42, true, 2), (43, true, 4), (45, true, 1), (47, true, 2), (48, true, 2), (51, true, 1), (52, true, 1), (54, true, 2), (56, true, 2), (58, true, 1), (61, true, 4), (62, true, 2), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 4), (68, true, 8), (70, true, 1), (71, true, 1), (72, true, 2), (74, true, 2), (77, true, 2), (80, false, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t5_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t5_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 5 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 5 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t5_sparse1)
    (cert := [(0, true, 28), (2, true, 28), (3, true, 28), (5, true, 6), (6, true, 28), (7, true, 28), (8, true, 28), (12, true, 14), (14, true, 12), (15, true, 28), (16, true, 28), (17, true, 14), (18, true, 28), (19, true, 28), (21, true, 16), (22, true, 6), (23, true, 10), (24, true, 16), (25, true, 14), (26, true, 28), (27, true, 28), (29, true, 28), (30, true, 16), (31, true, 224), (32, true, 16), (34, true, 16), (36, true, 42), (37, true, 12), (38, true, 4), (39, true, 22), (41, true, 8), (42, true, 28), (44, true, 42), (46, true, 16), (49, true, 28), (50, true, 18), (51, true, 12), (52, true, 4), (53, true, 12), (54, true, 28), (55, true, 22), (57, true, 8), (59, true, 28), (60, true, 14), (62, true, 28), (63, true, 14), (65, true, 42), (67, true, 42), (69, true, 84), (70, true, 16), (71, true, 5), (73, true, 14), (74, true, 28), (75, true, 28), (77, true, 28), (80, true, 28), (81, false, 224)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t5_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
