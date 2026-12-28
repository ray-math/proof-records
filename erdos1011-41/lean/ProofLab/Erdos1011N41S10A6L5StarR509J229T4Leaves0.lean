import ProofLab.Erdos1011N41S10A6L5StarR509J229T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R509J229t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 4 ++ [⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 4 ++ [⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R509J229t4_sparse0)
    (cert := [(4, true, 10), (5, true, 5), (6, true, 5), (7, true, 5), (8, true, 5), (9, true, 5), (10, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 5), (17, true, 100), (23, true, 55), (24, true, 55), (27, true, 55), (28, true, 45), (29, true, 45), (31, true, 55), (32, true, 32), (33, true, 67), (34, true, 66), (35, true, 255), (39, true, 165), (48, true, 10), (49, true, 5), (50, true, 10), (51, true, 5), (52, true, 10), (53, true, 10), (54, true, 10), (55, true, 10), (56, true, 5), (57, true, 10), (58, true, 5), (59, true, 10), (60, true, 10), (66, true, 55), (67, true, 111), (68, true, 54), (70, true, 111), (71, true, 34), (72, true, 121), (74, true, 66), (75, true, 10), (76, true, 100), (86, true, 55), (95, false, 310)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R509J229t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R509J229t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R509J229t4_sparse0)
    (cert := [(0, true, 34), (1, true, 17), (2, true, 34), (3, true, 19), (4, true, 9), (10, true, 34), (11, true, 20), (13, true, 88), (14, true, 34), (15, true, 34), (18, true, 9), (19, true, 25), (20, true, 25), (21, true, 34), (22, true, 9), (23, true, 17), (24, true, 17), (25, true, 15), (26, true, 10), (27, true, 17), (30, true, 8), (31, true, 17), (34, true, 51), (36, true, 79), (37, true, 17), (38, true, 17), (39, true, 17), (40, true, 54), (41, true, 62), (42, true, 25), (43, true, 25), (44, true, 25), (45, true, 25), (46, true, 25), (47, true, 25), (52, true, 9), (55, true, 34), (57, true, 16), (61, true, 8), (62, true, 1), (63, true, 7), (64, true, 8), (65, true, 8), (66, true, 17), (67, true, 17), (68, true, 17), (69, true, 17), (72, true, 14), (73, true, 20), (75, true, 34), (77, true, 8), (78, true, 8), (79, true, 2), (80, true, 6), (81, true, 8), (82, true, 8), (83, true, 8), (84, true, 8), (85, true, 9), (87, true, 34), (88, true, 34), (89, true, 34), (90, true, 24), (91, true, 34), (92, true, 34), (93, true, 34), (94, true, 25), (95, true, 62), (96, false, 54), (97, false, 62)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R509J229t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
