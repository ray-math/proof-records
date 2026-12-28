import ProofLab.Erdos1011N41S10A6L5StarR255J101T3Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J101t3_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J101t3_sparse5)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (13, true, 20), (15, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 20), (22, true, 2), (23, true, 106), (24, true, 2), (26, true, 2), (27, true, 8), (28, true, 4), (29, true, 2), (31, true, 16), (32, true, 2), (33, true, 2), (34, true, 2), (35, true, 2), (36, true, 120), (41, true, 4), (42, true, 20), (45, true, 24), (47, true, 4), (50, true, 24), (51, true, 4), (52, true, 20), (53, true, 20), (54, true, 20), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 14), (59, true, 42), (63, true, 24), (64, true, 2), (65, true, 2), (67, true, 4), (71, true, 2), (72, true, 4), (73, true, 2), (75, true, 2), (77, true, 9), (79, true, 2), (80, true, 2), (81, true, 2), (82, true, 2), (84, true, 106), (86, true, 6), (87, false, 4), (89, true, 2), (90, false, 2), (93, false, 120)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J101t3_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J101t3_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J101t3_sparse5)
    (cert := [(0, true, 25), (1, true, 32), (2, true, 7), (3, true, 12), (4, true, 32), (5, true, 32), (6, true, 7), (7, true, 20), (8, true, 32), (9, true, 25), (10, true, 32), (11, true, 32), (12, true, 7), (14, true, 32), (16, true, 32), (18, true, 6), (19, true, 6), (20, true, 6), (22, true, 6), (24, true, 6), (25, true, 32), (26, true, 6), (27, true, 20), (29, true, 32), (30, true, 32), (34, true, 6), (37, true, 32), (38, true, 32), (39, true, 32), (40, true, 14), (41, true, 24), (43, true, 14), (44, true, 24), (46, true, 12), (48, true, 26), (49, true, 12), (51, true, 12), (60, true, 32), (61, true, 26), (62, true, 12), (64, true, 12), (66, true, 12), (68, true, 2), (69, true, 2), (70, true, 2), (72, true, 12), (74, true, 6), (76, true, 6), (78, true, 10), (79, true, 32), (80, true, 32), (81, true, 32), (82, true, 25), (85, true, 32), (86, true, 14), (89, true, 32), (91, true, 32), (93, true, 96)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J101t3_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
