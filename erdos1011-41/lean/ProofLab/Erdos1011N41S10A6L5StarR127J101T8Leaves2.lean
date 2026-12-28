import ProofLab.Erdos1011N41S10A6L5StarR127J101T8Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t8_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 8 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 8 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t8_sparse2)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 4), (3, true, 4), (6, true, 4), (8, true, 4), (9, true, 4), (10, true, 4), (11, true, 8), (12, true, 4), (13, true, 4), (15, true, 1), (18, true, 1), (20, true, 1), (21, true, 4), (23, true, 4), (24, true, 4), (25, true, 56), (28, true, 60), (29, true, 1), (32, true, 1), (34, true, 1), (35, true, 12), (38, true, 1), (40, true, 1), (42, true, 1), (44, true, 12), (45, true, 3), (46, true, 4), (47, true, 2), (48, true, 4), (49, true, 4), (50, true, 3), (51, true, 2), (52, true, 4), (53, true, 4), (54, true, 3), (55, true, 2), (57, true, 4), (60, true, 12), (63, true, 12), (65, true, 4), (66, true, 4), (67, true, 4), (68, true, 12), (69, true, 1), (70, true, 5), (73, true, 60), (74, true, 4), (75, true, 4), (76, false, 56), (79, true, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t8_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t8_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 8 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 8 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t8_sparse2)
    (cert := [(0, true, 3), (3, true, 3), (4, true, 3), (5, true, 3), (7, true, 3), (8, true, 3), (10, true, 3), (11, true, 1), (12, true, 3), (14, true, 3), (16, true, 1), (17, true, 1), (18, true, 1), (19, true, 1), (20, true, 2), (22, true, 2), (23, true, 2), (25, true, 7), (26, true, 3), (27, true, 10), (30, true, 2), (31, true, 2), (33, true, 2), (35, true, 1), (36, true, 3), (37, true, 2), (39, true, 2), (41, true, 1), (43, true, 1), (44, true, 4), (45, true, 3), (47, true, 3), (49, true, 1), (51, true, 3), (52, true, 2), (53, true, 1), (55, true, 3), (56, true, 1), (57, true, 1), (58, true, 1), (59, true, 3), (61, true, 2), (62, true, 1), (63, true, 1), (64, true, 1), (66, true, 3), (68, true, 4), (69, true, 2), (71, true, 3), (72, true, 3), (73, true, 10), (75, true, 3), (76, false, 7), (78, true, 13)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t8_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
