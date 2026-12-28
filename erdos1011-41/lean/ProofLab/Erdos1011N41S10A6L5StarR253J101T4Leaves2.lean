import ProofLab.Erdos1011N41S10A6L5StarR253J101T4Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t4_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t4_sparse2)
    (cert := [(2, true, 4), (3, true, 4), (4, true, 2), (5, true, 36), (8, true, 4), (9, true, 4), (10, true, 4), (11, true, 2), (12, true, 4), (13, true, 4), (15, true, 4), (16, true, 3), (17, true, 3), (18, true, 2), (19, true, 4), (21, true, 1), (22, true, 2), (23, true, 3), (24, true, 26), (26, true, 3), (27, true, 32), (30, true, 6), (32, true, 3), (34, true, 3), (35, true, 1), (36, true, 3), (37, true, 4), (38, true, 1), (40, true, 3), (42, true, 1), (43, true, 1), (44, true, 7), (45, true, 6), (49, true, 6), (50, true, 2), (51, true, 4), (53, true, 2), (54, true, 4), (55, true, 6), (57, true, 12), (59, true, 2), (60, true, 1), (61, true, 4), (62, true, 1), (64, true, 4), (66, true, 3), (68, true, 4), (69, true, 4), (70, true, 2), (71, true, 4), (72, true, 4), (73, false, 32), (74, true, 26)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t4_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t4_sparse2)
    (cert := [(0, true, 12), (1, true, 12), (3, true, 12), (5, true, 6), (6, true, 6), (7, true, 6), (8, true, 12), (9, true, 12), (10, true, 6), (11, true, 12), (12, true, 12), (14, true, 12), (15, true, 12), (16, true, 5), (17, true, 5), (18, true, 12), (20, true, 12), (22, true, 5), (23, true, 5), (25, true, 5), (28, true, 12), (29, true, 156), (31, true, 24), (33, true, 5), (34, true, 5), (35, true, 7), (37, true, 12), (38, true, 7), (39, true, 3), (40, true, 2), (41, true, 3), (42, true, 7), (43, true, 10), (44, true, 12), (46, true, 24), (47, true, 12), (48, true, 12), (52, true, 24), (53, true, 12), (54, true, 12), (56, true, 24), (58, true, 48), (59, true, 5), (61, true, 12), (62, true, 2), (63, true, 2), (64, true, 12), (65, true, 1), (66, true, 5), (67, true, 7), (68, true, 12), (69, true, 12), (70, true, 12), (71, true, 12), (72, true, 12), (73, true, 12), (74, false, 156)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
