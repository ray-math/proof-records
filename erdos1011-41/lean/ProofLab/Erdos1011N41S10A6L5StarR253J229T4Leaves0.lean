import ProofLab.Erdos1011N41S10A6L5StarR253J229T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J229t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 229 4 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 229 4 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J229t4_sparse0)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (4, true, 2), (5, true, 2), (7, true, 6), (8, true, 2), (9, true, 2), (10, true, 2), (12, true, 1), (13, true, 1), (15, true, 1), (16, true, 2), (19, true, 2), (20, true, 2), (27, true, 1), (29, true, 1), (31, true, 2), (33, true, 2), (34, true, 4), (43, true, 2), (46, true, 2), (47, true, 2), (48, true, 2), (52, true, 2), (55, true, 2), (57, true, 2), (63, true, 2), (69, true, 1), (70, true, 1), (76, true, 2), (79, true, 1), (80, true, 1), (83, true, 2), (84, true, 1), (85, true, 1), (87, true, 1), (89, true, 2), (91, true, 2), (92, true, 2), (93, true, 2), (94, true, 2), (95, true, 2), (96, true, 2), (98, false, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J229t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J229t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 229 4 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 229 4 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J229t4_sparse0)
    (cert := [(3, true, 30), (6, true, 30), (7, true, 30), (8, true, 30), (9, true, 30), (10, true, 30), (11, true, 25), (12, true, 5), (13, true, 30), (14, true, 30), (17, true, 5), (18, true, 30), (20, true, 30), (21, true, 5), (22, true, 5), (23, true, 5), (24, true, 5), (25, true, 5), (26, true, 5), (27, true, 20), (28, true, 15), (30, true, 30), (32, true, 6), (33, true, 24), (35, true, 30), (36, true, 255), (37, true, 5), (38, true, 5), (39, true, 5), (40, true, 5), (41, true, 5), (42, true, 5), (44, true, 35), (45, true, 30), (47, true, 6), (49, true, 30), (50, true, 24), (51, true, 6), (52, true, 12), (53, true, 12), (54, true, 6), (55, true, 30), (56, true, 36), (58, true, 5), (59, true, 5), (60, true, 5), (61, true, 5), (62, true, 5), (64, true, 35), (65, true, 5), (66, true, 5), (67, true, 5), (68, true, 5), (71, true, 35), (72, true, 5), (73, true, 5), (74, true, 5), (75, true, 10), (77, true, 25), (78, true, 5), (81, true, 35), (82, true, 25), (83, true, 10), (85, true, 35), (86, true, 5), (87, true, 10), (88, true, 30), (89, true, 25), (90, true, 30), (91, true, 30), (92, true, 30), (94, true, 30), (95, true, 30), (96, true, 30), (97, true, 30), (98, true, 30), (99, false, 255)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J229t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
