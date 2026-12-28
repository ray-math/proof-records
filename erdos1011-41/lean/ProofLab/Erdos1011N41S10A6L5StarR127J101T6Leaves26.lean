import ProofLab.Erdos1011N41S10A6L5StarR127J101T6Sparse26

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t6_leaf52 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t6_sparse26)
    (cert := [(0, true, 16), (2, true, 16), (3, true, 16), (4, true, 16), (5, true, 16), (7, true, 16), (9, true, 16), (12, true, 9), (13, true, 5), (14, true, 4), (15, true, 7), (16, true, 2), (17, true, 16), (18, true, 16), (19, true, 16), (20, true, 16), (21, true, 16), (22, true, 16), (23, true, 16), (27, true, 16), (28, true, 16), (29, true, 9), (31, true, 9), (32, true, 9), (35, true, 16), (36, true, 7), (37, true, 2), (39, true, 9), (40, true, 9), (41, true, 16), (42, true, 3), (43, true, 14), (44, true, 8), (46, true, 7), (47, true, 11), (49, true, 7), (50, true, 2), (53, true, 7), (54, true, 16), (55, true, 2), (57, true, 2), (59, true, 16), (61, true, 16), (63, true, 16), (65, true, 16), (66, true, 1), (67, true, 7), (68, true, 16), (70, true, 16), (71, true, 16), (72, true, 16), (74, true, 32), (75, true, 48), (76, true, 16), (78, true, 32)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t6_sparse26_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t6_leaf53 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t6_sparse26)
    (cert := [(0, true, 16), (1, true, 16), (3, true, 16), (4, true, 16), (6, true, 16), (7, true, 16), (8, true, 16), (10, true, 16), (11, true, 16), (12, true, 13), (13, true, 13), (15, true, 13), (17, true, 16), (18, true, 64), (19, true, 16), (20, true, 16), (22, true, 16), (24, true, 16), (25, true, 16), (26, true, 48), (30, true, 13), (31, true, 13), (32, true, 3), (33, true, 10), (34, true, 16), (36, true, 3), (37, true, 10), (38, true, 3), (39, true, 10), (40, true, 13), (41, true, 16), (42, true, 5), (43, true, 6), (44, true, 16), (45, true, 2), (48, true, 29), (50, true, 1), (51, true, 3), (52, true, 6), (53, true, 3), (54, true, 6), (56, true, 20), (57, true, 10), (58, true, 16), (60, true, 16), (62, true, 16), (64, true, 16), (66, true, 5), (67, true, 3), (69, true, 16), (70, true, 16), (71, true, 16), (72, true, 16), (74, true, 16), (75, true, 96), (77, true, 32), (78, false, 48)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t6_sparse26_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
