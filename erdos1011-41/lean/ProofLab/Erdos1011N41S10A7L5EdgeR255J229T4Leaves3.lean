import ProofLab.Erdos1011N41S10A7L5EdgeR255J229T4Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R255J229t4_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 4 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 4 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R255J229t4_sparse3)
    (cert := [(0, true, 70), (1, true, 10), (4, true, 5), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 10), (19, true, 10), (21, true, 5), (22, true, 5), (23, true, 5), (24, true, 10), (25, true, 5), (26, true, 65), (27, true, 60), (30, true, 5), (31, true, 5), (32, true, 10), (34, true, 6), (35, true, 6), (36, true, 3), (37, true, 6), (38, true, 6), (39, true, 3), (40, true, 1), (41, true, 11), (42, true, 5), (43, true, 5), (44, true, 5), (45, true, 10), (47, true, 10), (49, true, 10), (51, true, 10), (53, true, 10), (54, true, 5), (55, true, 5), (57, true, 20), (58, true, 5), (59, true, 5), (61, true, 5), (62, true, 10), (63, true, 10), (64, true, 10), (66, true, 5), (68, true, 65), (69, false, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R255J229t4_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R255J229t4_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 4 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 4 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R255J229t4_sparse3)
    (cert := [(0, true, 1), (1, true, 2), (2, true, 2), (3, true, 1), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 11), (21, true, 1), (22, true, 1), (23, true, 1), (24, true, 2), (25, true, 1), (28, true, 12), (29, true, 1), (30, true, 1), (31, true, 1), (32, true, 2), (33, true, 12), (34, true, 1), (35, true, 1), (36, true, 1), (37, true, 1), (38, true, 1), (39, true, 1), (41, true, 2), (42, true, 1), (43, true, 1), (44, true, 1), (45, true, 2), (46, true, 2), (48, true, 2), (50, true, 2), (52, true, 2), (54, true, 2), (56, true, 4), (58, true, 1), (60, true, 1), (61, true, 1), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 2), (69, true, 13), (71, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R255J229t4_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
