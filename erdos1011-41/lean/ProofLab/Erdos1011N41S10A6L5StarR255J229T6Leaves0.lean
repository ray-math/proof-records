import ProofLab.Erdos1011N41S10A6L5StarR255J229T6Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t6_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 6 ++ [⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 6 ++ [⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t6_sparse0)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (11, true, 5), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 10), (21, true, 10), (23, true, 10), (24, true, 10), (25, true, 10), (26, true, 40), (29, true, 10), (31, true, 10), (32, true, 12), (33, true, 6), (34, true, 2), (37, true, 20), (38, true, 12), (39, true, 12), (40, true, 6), (41, true, 12), (42, true, 2), (44, true, 20), (47, true, 20), (48, true, 10), (50, true, 5), (51, true, 5), (53, true, 5), (54, true, 5), (55, true, 5), (56, true, 5), (59, true, 10), (60, true, 5), (63, true, 10), (64, true, 10), (65, true, 10), (66, true, 10), (67, true, 10), (68, true, 10), (69, false, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J229t6_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t6_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 6 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 6 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t6_sparse0)
    (cert := [(0, true, 4), (2, true, 4), (3, true, 4), (4, true, 4), (5, true, 4), (6, true, 4), (7, true, 4), (8, true, 4), (9, true, 4), (10, true, 2), (11, true, 4), (12, true, 4), (13, true, 4), (14, true, 3), (15, true, 3), (17, true, 3), (19, true, 4), (20, true, 2), (22, true, 26), (23, true, 3), (24, true, 3), (27, true, 3), (28, true, 2), (30, true, 6), (32, true, 4), (33, true, 4), (34, true, 1), (35, true, 4), (36, true, 4), (37, true, 1), (38, true, 3), (39, true, 7), (40, true, 2), (43, true, 1), (44, true, 3), (45, true, 5), (46, true, 6), (49, true, 6), (50, true, 6), (52, true, 6), (55, true, 6), (57, true, 2), (58, true, 4), (61, true, 3), (62, true, 4), (63, true, 4), (64, true, 4), (66, true, 4), (67, true, 4), (68, true, 4), (70, false, 2), (72, false, 26)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J229t6_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
