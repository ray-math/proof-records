import ProofLab.Erdos1011N41S10A6L5StarR127J101T6Sparse15

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t6_leaf30 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t6_sparse15)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (6, true, 14), (7, true, 14), (8, true, 14), (10, true, 14), (11, true, 14), (13, true, 11), (14, true, 11), (17, true, 11), (18, true, 14), (19, true, 14), (20, true, 42), (24, true, 14), (25, true, 14), (26, true, 14), (27, true, 8), (28, true, 3), (30, true, 11), (31, true, 8), (32, true, 3), (34, true, 14), (36, true, 14), (38, true, 11), (40, true, 11), (42, true, 11), (43, true, 14), (44, true, 14), (46, true, 6), (47, true, 14), (48, true, 4), (49, true, 1), (51, true, 14), (53, true, 11), (54, true, 3), (55, true, 3), (58, true, 2), (59, true, 6), (60, true, 3), (63, true, 16), (64, true, 14), (67, true, 14), (69, true, 14), (70, true, 14), (72, true, 4), (73, true, 3), (74, true, 14), (75, true, 14), (76, true, 14), (77, true, 14), (78, true, 14), (79, true, 56), (81, false, 14), (82, false, 14), (85, false, 8), (87, true, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t6_sparse15_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t6_leaf31 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t6_sparse15)
    (cert := [(0, true, 14), (2, true, 14), (3, true, 14), (4, true, 14), (5, true, 14), (8, true, 14), (9, true, 14), (10, true, 14), (11, true, 14), (12, true, 3), (13, true, 8), (15, true, 11), (16, true, 11), (18, true, 14), (19, true, 14), (20, true, 42), (21, true, 14), (22, true, 14), (23, true, 14), (27, true, 11), (29, true, 11), (31, true, 3), (33, true, 8), (35, true, 14), (37, true, 6), (39, true, 5), (40, true, 11), (41, true, 11), (43, true, 28), (45, true, 14), (48, true, 6), (49, true, 19), (50, true, 3), (51, true, 8), (52, true, 14), (56, true, 6), (57, true, 2), (60, true, 3), (61, true, 14), (62, true, 1), (63, true, 7), (65, true, 14), (66, true, 14), (68, true, 14), (71, true, 14), (72, true, 4), (73, true, 3), (74, true, 14), (75, true, 14), (76, true, 14), (77, true, 14), (79, true, 56), (82, false, 28), (85, false, 8), (86, true, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t6_sparse15_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
