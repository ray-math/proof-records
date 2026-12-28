import ProofLab.Erdos1011N41S10A7L5EdgeR255J229T5Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R255J229t5_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 5 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 5 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R255J229t5_sparse3)
    (cert := [(0, true, 15), (1, true, 20), (2, true, 5), (3, true, 20), (4, true, 20), (5, true, 20), (6, true, 20), (7, true, 5), (8, true, 20), (9, true, 10), (10, true, 20), (11, true, 20), (12, true, 20), (13, true, 20), (14, true, 20), (15, true, 20), (16, true, 20), (17, true, 20), (18, true, 20), (19, true, 15), (20, true, 15), (21, true, 15), (22, true, 10), (23, true, 20), (24, true, 15), (25, true, 190), (27, true, 15), (28, true, 15), (29, true, 15), (31, true, 30), (32, true, 19), (33, true, 26), (35, true, 26), (36, true, 19), (38, true, 21), (39, true, 41), (40, true, 7), (41, true, 3), (42, true, 5), (43, true, 2), (44, true, 38), (45, true, 20), (46, true, 7), (47, true, 3), (49, true, 30), (51, true, 30), (53, true, 30), (54, true, 10), (55, true, 20), (57, true, 30), (61, true, 60), (62, true, 15), (63, true, 15), (64, true, 15), (67, true, 20), (68, true, 20), (69, true, 20), (70, true, 20), (73, true, 15), (74, false, 190)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R255J229t5_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R255J229t5_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 5 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 5 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R255J229t5_sparse3)
    (cert := [(1, true, 20), (2, true, 20), (3, true, 20), (4, true, 20), (5, true, 20), (6, true, 20), (7, true, 20), (8, true, 20), (10, true, 20), (11, true, 20), (12, true, 20), (13, true, 20), (14, true, 20), (15, true, 20), (16, true, 20), (17, true, 20), (18, true, 20), (19, true, 10), (20, true, 10), (21, true, 10), (23, true, 5), (24, true, 10), (26, true, 20), (27, true, 10), (28, true, 10), (30, true, 5), (32, true, 12), (33, true, 12), (34, true, 6), (35, true, 12), (36, true, 12), (37, true, 6), (38, true, 2), (39, true, 22), (42, true, 10), (43, true, 10), (44, true, 10), (45, true, 20), (48, true, 5), (50, true, 5), (52, true, 5), (54, true, 5), (56, true, 5), (58, true, 5), (59, true, 15), (60, true, 5), (65, true, 5), (66, true, 5), (67, true, 20), (68, true, 20), (69, true, 20), (70, true, 20), (74, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R255J229t5_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
