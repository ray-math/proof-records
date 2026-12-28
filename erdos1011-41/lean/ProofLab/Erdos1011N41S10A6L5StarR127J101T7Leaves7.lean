import ProofLab.Erdos1011N41S10A6L5StarR127J101T7Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t7_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 7 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 7 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t7_sparse7)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 14), (4, true, 6), (6, true, 8), (8, true, 14), (9, true, 14), (10, true, 14), (12, true, 7), (15, true, 10), (18, true, 10), (21, true, 10), (24, true, 14), (28, true, 14), (29, true, 14), (30, true, 14), (33, true, 14), (34, true, 2), (35, true, 8), (36, true, 6), (37, true, 4), (39, true, 4), (40, true, 6), (42, true, 14), (45, true, 6), (46, true, 4), (48, true, 10), (50, true, 10), (51, true, 14), (53, true, 4), (54, true, 14), (56, true, 6), (57, true, 8), (58, true, 4), (59, true, 8), (61, true, 4), (62, true, 6), (63, true, 14), (64, true, 4), (68, true, 6), (69, true, 6), (70, true, 7), (73, true, 7), (74, true, 7), (76, true, 7), (78, true, 14), (80, true, 14), (82, true, 3), (83, true, 4), (86, true, 14), (87, true, 14), (88, true, 14), (91, true, 42), (92, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t7_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t7_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 7 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 7 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t7_sparse7)
    (cert := [(0, true, 64), (3, true, 18), (4, true, 18), (5, true, 18), (7, true, 18), (8, true, 18), (10, true, 18), (11, true, 4), (12, true, 18), (13, true, 16), (14, true, 2), (16, true, 7), (17, true, 4), (18, true, 7), (19, true, 4), (20, true, 4), (21, true, 7), (22, true, 14), (23, true, 8), (25, true, 64), (26, true, 64), (27, true, 46), (31, true, 18), (32, true, 18), (34, true, 3), (35, true, 8), (36, true, 11), (38, true, 11), (41, true, 20), (43, true, 2), (44, true, 11), (47, true, 11), (49, true, 11), (52, true, 22), (53, true, 18), (55, true, 15), (57, true, 7), (60, true, 8), (61, true, 18), (63, true, 3), (65, true, 18), (66, true, 10), (67, true, 2), (71, true, 10), (72, true, 12), (74, true, 18), (75, true, 4), (77, true, 22), (79, true, 6), (81, true, 16), (83, true, 11), (84, true, 64), (85, true, 18), (86, true, 64), (88, true, 18), (89, true, 128), (90, true, 36), (91, false, 46)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t7_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
