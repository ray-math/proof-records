import ProofLab.Erdos1011N41S10A6L5StarR127J101T6Sparse14

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t6_leaf28 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t6_sparse14)
    (cert := [(0, true, 1206), (2, true, 28), (3, true, 28), (4, true, 28), (5, true, 28), (6, true, 28), (7, true, 28), (8, true, 28), (9, true, 28), (10, true, 28), (11, true, 34), (12, true, 28), (13, true, 28), (14, true, 56), (15, true, 56), (16, true, 18), (17, true, 28), (18, true, 16), (19, true, 28), (20, true, 28), (21, true, 6), (22, true, 28), (23, true, 28), (24, true, 6), (25, true, 56), (26, true, 28), (27, true, 28), (28, true, 56), (29, true, 56), (31, true, 60), (32, true, 58), (33, true, 1206), (34, true, 1946), (35, true, 1178), (39, true, 28), (40, true, 28), (41, true, 56), (42, true, 10), (43, true, 52), (45, true, 62), (47, true, 62), (48, true, 396), (49, true, 56), (50, true, 56), (51, true, 56), (52, true, 56), (54, true, 118), (56, true, 62), (57, true, 62), (58, true, 62), (59, true, 344), (60, true, 56), (61, true, 56), (62, true, 56), (63, true, 56), (64, true, 118), (68, true, 124), (69, true, 56), (73, true, 124), (74, true, 62), (76, true, 124), (77, true, 56), (78, true, 56), (79, true, 118), (81, true, 56), (82, true, 28), (83, true, 28), (84, true, 118), (86, true, 56), (87, true, 118), (90, true, 118), (91, true, 28), (92, true, 3), (94, true, 1178), (95, true, 1206), (96, true, 28), (97, true, 28), (98, true, 3152), (100, false, 396), (101, false, 344), (104, false, 62), (107, true, 56), (108, false, 1178)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t6_sparse14_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t6_leaf29 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t6_sparse14)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 14), (4, true, 14), (8, true, 14), (9, true, 14), (10, true, 14), (12, true, 14), (13, true, 14), (16, true, 2), (18, true, 10), (20, true, 12), (22, true, 2), (23, true, 6), (24, true, 4), (30, true, 14), (36, true, 14), (37, true, 14), (38, true, 56), (39, true, 14), (40, true, 14), (42, true, 12), (44, true, 12), (46, true, 12), (48, true, 4), (53, true, 14), (55, true, 2), (56, true, 10), (57, true, 12), (58, true, 12), (59, true, 38), (65, true, 14), (66, true, 14), (67, true, 12), (70, true, 2), (71, true, 2), (72, true, 14), (73, true, 8), (74, true, 10), (75, true, 8), (76, true, 18), (80, true, 14), (85, true, 14), (88, true, 4), (89, true, 10), (90, true, 14), (92, true, 5), (93, true, 2), (95, true, 14), (96, true, 14), (97, true, 14), (100, false, 4), (101, false, 38), (104, false, 10), (107, true, 28), (108, true, 84)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t6_sparse14_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
