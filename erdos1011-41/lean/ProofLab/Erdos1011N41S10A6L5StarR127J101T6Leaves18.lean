import ProofLab.Erdos1011N41S10A6L5StarR127J101T6Sparse18

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t6_leaf36 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t6_sparse18)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (3, true, 8), (4, true, 8), (5, true, 1), (6, true, 8), (7, true, 8), (8, true, 8), (9, true, 8), (10, true, 8), (12, true, 8), (15, true, 9), (16, true, 3), (17, true, 4), (18, true, 9), (19, true, 2), (20, true, 5), (21, true, 8), (22, true, 8), (27, true, 8), (28, true, 8), (29, true, 8), (30, true, 8), (32, true, 8), (34, true, 240), (37, true, 16), (39, true, 16), (41, true, 16), (48, true, 16), (49, true, 6), (50, true, 9), (51, true, 1), (52, true, 7), (53, true, 9), (55, true, 8), (56, true, 8), (57, true, 8), (63, true, 8), (65, true, 8), (68, true, 32), (72, true, 32), (73, true, 1), (74, true, 17), (77, true, 32), (80, true, 8), (82, true, 8), (87, true, 16), (92, true, 16), (94, true, 16), (95, true, 8), (98, true, 8), (99, true, 8), (100, true, 8), (101, true, 16), (104, true, 8), (107, false, 16), (109, true, 8), (110, false, 240)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t6_sparse18_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t6_leaf37 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t6_sparse18)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 14), (6, true, 14), (7, true, 14), (8, true, 14), (9, true, 14), (11, true, 14), (13, true, 4), (14, true, 4), (16, true, 7), (18, true, 7), (22, true, 7), (23, true, 4), (24, true, 4), (25, true, 4), (26, true, 4), (27, true, 18), (29, true, 14), (30, true, 140), (31, true, 14), (32, true, 14), (33, true, 4), (35, true, 140), (36, true, 7), (38, true, 7), (40, true, 7), (42, true, 126), (43, true, 4), (44, true, 4), (45, true, 4), (46, true, 4), (47, true, 18), (49, true, 7), (52, true, 7), (54, true, 7), (57, true, 14), (58, true, 14), (59, true, 4), (60, true, 4), (61, true, 4), (62, true, 4), (63, true, 2), (64, true, 10), (65, true, 6), (66, true, 14), (67, true, 7), (69, true, 4), (70, true, 7), (71, true, 14), (75, true, 7), (76, true, 14), (78, true, 4), (79, true, 4), (81, true, 18), (83, true, 4), (84, true, 4), (85, true, 14), (86, true, 4), (88, true, 4), (89, true, 2), (90, true, 14), (91, true, 2), (93, true, 18), (96, true, 4), (97, true, 3), (98, true, 14), (99, true, 14), (100, true, 14), (101, true, 154), (103, false, 126), (104, true, 28), (109, true, 28), (110, true, 140)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t6_sparse18_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
