import ProofLab.Erdos1011N41S10A5L5R255J229T4Sparse9

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J229t4_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 4 ++ [⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 4 ++ [⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J229t4_sparse9)
    (cert := [(0, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 4), (12, true, 5), (13, true, 5), (14, true, 5), (15, true, 4), (17, true, 4), (22, true, 10), (23, true, 10), (24, true, 10), (25, true, 10), (26, true, 4), (28, true, 4), (29, true, 4), (30, true, 5), (31, true, 5), (32, true, 5), (33, true, 4), (34, true, 4), (36, true, 2), (38, true, 2), (39, true, 4), (42, true, 4), (44, true, 6), (45, true, 6), (46, true, 3), (47, true, 5), (48, true, 5), (49, true, 5), (51, true, 10), (52, true, 6), (53, true, 6), (54, true, 3), (55, true, 1), (56, true, 11), (57, true, 2), (60, true, 2), (62, true, 2), (63, true, 2), (65, true, 4), (66, true, 4), (68, true, 4), (69, true, 4), (72, true, 4), (75, true, 4), (76, true, 2), (77, true, 2), (78, true, 2), (79, true, 2), (80, true, 4), (81, true, 1), (82, true, 10), (83, true, 10), (84, true, 10), (85, true, 10), (86, true, 10), (87, true, 10), (88, true, 6), (89, true, 10), (92, true, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J229t4_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J229t4_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 4 ++ [⟨[(549, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 4 ++ [⟨[(549, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J229t4_sparse9)
    (cert := [(1, true, 20), (2, true, 20), (3, true, 20), (5, true, 20), (6, true, 20), (7, true, 20), (8, true, 20), (9, true, 20), (11, true, 7), (12, true, 10), (13, true, 10), (14, true, 10), (16, true, 7), (17, true, 3), (18, true, 4), (19, true, 20), (20, true, 20), (21, true, 20), (27, true, 7), (28, true, 7), (29, true, 7), (30, true, 10), (31, true, 10), (32, true, 10), (33, true, 7), (34, true, 5), (35, true, 2), (37, true, 7), (40, true, 1), (41, true, 6), (43, true, 7), (44, true, 12), (45, true, 12), (46, true, 6), (47, true, 12), (48, true, 12), (49, true, 6), (50, true, 2), (51, true, 22), (52, true, 10), (53, true, 10), (54, true, 10), (56, true, 20), (58, true, 5), (59, true, 2), (61, true, 6), (63, true, 1), (64, true, 7), (67, true, 7), (68, true, 7), (70, true, 7), (71, true, 3), (73, true, 4), (74, true, 7), (76, true, 7), (79, true, 7), (80, true, 7), (81, true, 3), (82, true, 20), (85, true, 20), (86, true, 20), (87, true, 20), (88, true, 20), (89, true, 13), (90, true, 20), (91, true, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J229t4_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
