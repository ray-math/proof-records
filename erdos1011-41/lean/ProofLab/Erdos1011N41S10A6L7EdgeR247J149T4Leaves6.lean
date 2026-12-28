import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T4Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t4_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 4 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 4 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t4_sparse6)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (8, true, 2), (9, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (24, true, 1), (27, true, 1), (29, true, 1), (31, true, 2), (37, true, 2), (38, true, 2), (42, true, 2), (44, true, 1), (45, true, 10), (49, true, 1), (51, true, 1), (53, true, 2), (58, true, 1), (60, true, 1), (61, true, 2), (62, true, 2), (63, true, 1), (66, true, 2), (67, true, 1), (69, true, 1), (71, true, 2), (72, true, 1), (73, true, 2), (74, true, 2), (76, true, 2), (77, true, 2), (79, true, 4), (83, true, 1), (85, true, 2), (86, true, 2), (89, true, 2), (91, true, 4), (94, true, 2), (95, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t4_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t4_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 4 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 4 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t4_sparse6)
    (cert := [(0, true, 58), (2, true, 68), (3, true, 48), (4, true, 58), (6, true, 58), (7, true, 10), (8, true, 68), (10, true, 68), (12, true, 68), (14, true, 68), (15, true, 68), (16, true, 68), (17, true, 4), (18, true, 6), (19, true, 10), (20, true, 10), (21, true, 10), (22, true, 10), (23, true, 10), (24, true, 29), (25, true, 10), (26, true, 10), (27, true, 29), (28, true, 10), (29, true, 29), (30, true, 10), (32, true, 10), (33, true, 10), (34, true, 6), (35, true, 4), (36, true, 20), (37, true, 68), (38, true, 68), (39, true, 68), (40, true, 20), (41, true, 58), (42, true, 68), (43, true, 10), (44, true, 29), (46, true, 68), (47, true, 10), (48, true, 10), (49, true, 29), (50, true, 10), (51, true, 29), (52, true, 10), (54, true, 10), (55, true, 2), (56, true, 8), (57, true, 10), (58, true, 29), (59, true, 10), (60, true, 29), (61, true, 58), (63, true, 29), (64, true, 10), (65, true, 10), (66, true, 58), (67, true, 29), (68, true, 10), (69, true, 19), (70, true, 10), (71, true, 58), (72, true, 29), (74, true, 2), (75, true, 8), (78, true, 58), (80, true, 10), (81, true, 10), (82, true, 10), (84, true, 29), (85, true, 58), (86, true, 58), (87, true, 10), (88, true, 68), (89, true, 58), (90, true, 10), (91, true, 244), (92, true, 58), (94, true, 68), (95, true, 68)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t4_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
