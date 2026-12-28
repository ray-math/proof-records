import ProofLab.Erdos1011N41S10A6L5StarR255J229T5Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 5 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 5 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t5_sparse0)
    (cert := [(1, true, 110), (2, true, 100), (3, true, 110), (5, true, 10), (6, true, 110), (7, true, 110), (8, true, 110), (9, true, 110), (10, true, 110), (12, true, 110), (13, true, 105), (16, true, 110), (17, true, 10), (18, true, 55), (19, true, 55), (20, true, 55), (21, true, 10), (22, true, 10), (23, true, 10), (24, true, 10), (25, true, 10), (26, true, 80), (27, true, 40), (28, true, 590), (30, true, 55), (32, true, 55), (33, true, 55), (34, true, 10), (35, true, 10), (36, true, 10), (37, true, 10), (38, true, 10), (39, true, 120), (41, true, 66), (42, true, 66), (43, true, 33), (44, true, 55), (45, true, 55), (46, true, 55), (47, true, 110), (48, true, 66), (49, true, 66), (50, true, 33), (51, true, 11), (52, true, 121), (53, true, 10), (54, true, 10), (55, true, 10), (56, true, 10), (57, true, 120), (59, true, 10), (60, true, 10), (61, true, 10), (62, true, 120), (64, true, 10), (65, true, 10), (66, true, 120), (68, true, 5), (69, true, 5), (71, true, 120), (72, true, 50), (73, true, 70), (74, true, 10), (75, true, 45), (77, true, 110), (78, true, 110), (79, true, 100), (80, true, 110), (81, true, 110), (82, true, 110), (83, true, 110), (85, false, 590)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J229t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t5_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 5 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 5 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t5_sparse0)
    (cert := [(0, true, 10), (1, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (14, true, 10), (15, true, 10), (18, true, 5), (19, true, 5), (20, true, 5), (27, true, 10), (29, true, 10), (30, true, 5), (31, true, 40), (32, true, 5), (33, true, 5), (40, true, 10), (41, true, 6), (42, true, 6), (43, true, 3), (44, true, 5), (45, true, 5), (46, true, 5), (47, true, 10), (48, true, 6), (49, true, 6), (50, true, 3), (51, true, 1), (52, true, 11), (58, true, 10), (63, true, 10), (67, true, 10), (70, true, 10), (73, true, 10), (75, true, 5), (76, true, 10), (77, true, 10), (78, true, 10), (80, true, 10), (81, true, 10), (82, true, 10), (85, true, 10), (86, false, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J229t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
