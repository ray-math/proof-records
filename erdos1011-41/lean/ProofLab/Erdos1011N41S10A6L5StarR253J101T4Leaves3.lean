import ProofLab.Erdos1011N41S10A6L5StarR253J101T4Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t4_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t4_sparse3)
    (cert := [(1, true, 45), (2, true, 90), (3, true, 90), (6, true, 90), (9, true, 45), (10, true, 45), (11, true, 45), (12, true, 90), (13, true, 90), (14, true, 45), (15, true, 10), (16, true, 45), (17, true, 45), (18, true, 90), (19, true, 7), (20, true, 50), (23, true, 50), (24, true, 7), (25, true, 7), (26, true, 7), (27, true, 7), (28, true, 7), (29, true, 76), (30, true, 31), (32, true, 50), (34, true, 50), (36, true, 50), (37, true, 90), (38, true, 677), (39, true, 587), (42, true, 7), (44, true, 7), (45, true, 7), (46, true, 7), (47, true, 7), (48, true, 107), (50, true, 50), (51, true, 7), (53, true, 50), (54, true, 20), (55, true, 90), (56, true, 40), (57, true, 40), (58, true, 10), (59, true, 90), (60, true, 20), (62, true, 40), (63, true, 7), (64, true, 7), (65, true, 7), (67, true, 107), (69, true, 7), (70, true, 7), (71, true, 7), (72, true, 107), (74, true, 7), (75, true, 107), (77, true, 24), (78, true, 83), (79, true, 69), (80, true, 38), (82, true, 207), (84, true, 20), (85, true, 30), (86, true, 40), (87, true, 20), (88, true, 90), (90, true, 7), (91, true, 43), (92, true, 632), (93, true, 90), (94, true, 90), (95, true, 90), (96, true, 83), (97, true, 90), (98, true, 90), (99, true, 677), (100, false, 587)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t4_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t4_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t4_sparse3)
    (cert := [(0, true, 9), (2, true, 9), (3, true, 9), (4, true, 9), (5, true, 9), (6, true, 18), (7, true, 16), (8, true, 9), (9, true, 18), (10, true, 9), (12, true, 18), (13, true, 18), (14, true, 9), (15, true, 2), (17, true, 18), (18, true, 18), (20, true, 10), (21, true, 4), (22, true, 6), (29, true, 2), (30, true, 18), (31, true, 2), (32, true, 8), (33, true, 8), (34, true, 2), (35, true, 10), (37, true, 18), (40, true, 18), (41, true, 18), (43, true, 106), (49, true, 20), (50, true, 10), (52, true, 4), (53, true, 6), (55, true, 18), (56, true, 12), (57, true, 10), (59, true, 4), (61, true, 8), (62, true, 18), (66, true, 2), (68, true, 18), (73, true, 20), (76, true, 20), (77, true, 18), (78, true, 2), (80, true, 20), (81, true, 14), (83, true, 26), (84, true, 10), (88, true, 18), (89, true, 12), (91, true, 10), (92, true, 18), (93, true, 18), (94, true, 18), (95, true, 2), (96, true, 18), (98, true, 18), (100, true, 36), (102, false, 106)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t4_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
