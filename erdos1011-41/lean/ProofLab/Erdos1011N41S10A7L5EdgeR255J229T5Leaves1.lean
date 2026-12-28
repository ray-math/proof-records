import ProofLab.Erdos1011N41S10A7L5EdgeR255J229T5Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R255J229t5_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 5 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 5 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R255J229t5_sparse1)
    (cert := [(0, true, 40), (1, true, 40), (2, true, 10), (3, true, 40), (4, true, 40), (5, true, 40), (6, true, 40), (7, true, 40), (8, true, 40), (9, true, 20), (10, true, 40), (11, true, 40), (12, true, 40), (13, true, 40), (14, true, 40), (15, true, 40), (16, true, 40), (17, true, 40), (18, true, 40), (19, true, 30), (20, true, 30), (21, true, 30), (22, true, 20), (23, true, 40), (24, true, 30), (25, true, 410), (27, true, 30), (28, true, 30), (30, true, 60), (31, true, 52), (32, true, 29), (33, true, 9), (34, true, 45), (35, true, 45), (37, true, 35), (38, true, 75), (39, true, 20), (41, true, 17), (42, true, 73), (43, true, 7), (44, true, 47), (45, true, 3), (46, true, 17), (48, true, 60), (50, true, 60), (52, true, 60), (53, true, 20), (54, true, 40), (56, true, 60), (59, true, 120), (60, true, 30), (61, true, 30), (62, true, 30), (65, true, 40), (66, true, 40), (67, true, 40), (68, true, 30), (71, false, 410)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R255J229t5_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R255J229t5_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 5 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 5 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R255J229t5_sparse1)
    (cert := [(0, true, 20), (1, true, 20), (2, true, 20), (3, true, 20), (4, true, 20), (5, true, 20), (6, true, 20), (7, true, 20), (8, true, 20), (10, true, 20), (11, true, 20), (12, true, 20), (13, true, 20), (14, true, 20), (15, true, 20), (16, true, 20), (17, true, 20), (18, true, 20), (19, true, 10), (20, true, 10), (21, true, 10), (23, true, 5), (24, true, 10), (26, true, 20), (27, true, 10), (28, true, 10), (29, true, 5), (31, true, 12), (32, true, 12), (33, true, 6), (34, true, 12), (35, true, 12), (36, true, 6), (37, true, 2), (38, true, 22), (40, true, 10), (41, true, 10), (42, true, 10), (44, true, 20), (47, true, 5), (49, true, 5), (51, true, 5), (54, true, 5), (55, true, 5), (57, true, 20), (58, true, 5), (63, true, 5), (64, true, 5), (65, true, 20), (66, true, 20), (67, true, 20), (71, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R255J229t5_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
