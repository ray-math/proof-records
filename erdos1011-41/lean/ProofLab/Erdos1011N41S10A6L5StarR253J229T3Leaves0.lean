import ProofLab.Erdos1011N41S10A6L5StarR253J229T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J229t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 229 3 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 229 3 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J229t3_sparse0)
    (cert := [(2, true, 30), (3, true, 30), (4, true, 30), (5, true, 30), (6, true, 30), (7, true, 30), (8, true, 30), (9, true, 15), (12, true, 15), (13, true, 15), (14, true, 10), (15, true, 10), (17, true, 10), (18, true, 28), (19, true, 12), (20, true, 10), (21, true, 20), (22, true, 20), (31, true, 30), (32, true, 10), (33, true, 38), (34, true, 2), (35, true, 120), (37, true, 40), (46, true, 30), (47, true, 28), (48, true, 12), (49, true, 8), (50, true, 26), (51, true, 26), (52, true, 26), (53, true, 40), (55, true, 70), (62, true, 15), (63, true, 15), (68, true, 30), (72, true, 30), (77, true, 30), (78, true, 30), (80, true, 30), (82, true, 5), (84, true, 10), (85, true, 30), (87, true, 30), (88, true, 30), (89, true, 30), (90, true, 30), (91, true, 30), (92, true, 30), (93, true, 30), (95, false, 130)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J229t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J229t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 229 3 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 229 3 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J229t3_sparse0)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 10), (4, true, 22), (5, true, 140), (6, true, 22), (7, true, 22), (8, true, 22), (10, true, 22), (11, true, 22), (13, true, 21), (16, true, 2), (19, true, 22), (22, true, 22), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 8), (30, true, 16), (33, true, 22), (36, true, 74), (37, true, 22), (38, true, 118), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 2), (43, true, 2), (44, true, 2), (45, true, 24), (47, true, 22), (51, true, 22), (52, true, 22), (53, true, 22), (54, true, 22), (55, true, 22), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 2), (60, true, 2), (61, true, 24), (64, true, 2), (65, true, 2), (66, true, 2), (67, true, 2), (68, true, 24), (69, true, 2), (70, true, 2), (71, true, 2), (73, true, 24), (74, true, 1), (75, true, 1), (76, true, 4), (77, true, 20), (78, true, 20), (79, true, 4), (81, true, 24), (83, true, 2), (84, true, 9), (85, true, 22), (86, true, 10), (87, true, 22), (88, true, 22), (89, true, 22), (90, true, 22), (91, true, 22), (92, true, 22), (93, true, 22), (94, false, 118), (95, true, 74)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J229t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
