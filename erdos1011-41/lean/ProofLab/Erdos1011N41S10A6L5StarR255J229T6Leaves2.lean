import ProofLab.Erdos1011N41S10A6L5StarR255J229T6Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t6_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 6 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 6 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t6_sparse2)
    (cert := [(0, true, 110), (3, true, 110), (4, true, 110), (5, true, 110), (6, true, 110), (7, true, 110), (8, true, 110), (9, true, 110), (10, true, 110), (11, true, 105), (12, true, 105), (13, true, 5), (14, true, 110), (15, true, 10), (16, true, 55), (17, true, 55), (18, true, 55), (19, true, 10), (20, true, 10), (21, true, 10), (22, true, 10), (23, true, 10), (24, true, 90), (25, true, 30), (26, true, 590), (28, true, 55), (30, true, 55), (31, true, 55), (32, true, 10), (33, true, 10), (34, true, 10), (35, true, 10), (36, true, 10), (37, true, 120), (39, true, 66), (40, true, 66), (41, true, 33), (42, true, 66), (43, true, 66), (44, true, 33), (45, true, 11), (46, true, 121), (47, true, 55), (48, true, 55), (49, true, 55), (51, true, 110), (52, true, 10), (53, true, 10), (54, true, 10), (55, true, 10), (56, true, 120), (58, true, 10), (59, true, 10), (60, true, 10), (61, true, 120), (63, true, 10), (64, true, 10), (65, true, 120), (67, true, 5), (68, true, 5), (70, true, 120), (71, true, 20), (72, true, 100), (73, true, 10), (74, true, 45), (75, true, 110), (76, true, 100), (77, true, 110), (79, true, 110), (80, true, 110), (81, true, 110), (86, false, 590)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J229t6_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t6_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 6 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 6 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t6_sparse2)
    (cert := [(1, true, 10), (2, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (14, true, 10), (16, true, 5), (17, true, 5), (18, true, 5), (25, true, 10), (27, true, 10), (28, true, 5), (29, true, 40), (30, true, 5), (31, true, 5), (38, true, 10), (39, true, 6), (40, true, 6), (41, true, 3), (42, true, 5), (43, true, 5), (44, true, 5), (46, true, 10), (47, true, 6), (48, true, 6), (49, true, 3), (50, true, 1), (51, true, 11), (57, true, 10), (62, true, 10), (66, true, 10), (69, true, 10), (72, true, 10), (74, true, 5), (76, true, 10), (77, true, 10), (78, true, 10), (79, true, 10), (80, true, 10), (81, true, 10), (82, true, 10), (86, true, 10), (87, false, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J229t6_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
