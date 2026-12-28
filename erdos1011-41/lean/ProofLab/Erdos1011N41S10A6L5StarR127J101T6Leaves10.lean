import ProofLab.Erdos1011N41S10A6L5StarR127J101T6Sparse10

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t6_leaf20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t6_sparse10)
    (cert := [(0, true, 182), (1, true, 182), (2, true, 156), (3, true, 182), (4, true, 182), (5, true, 182), (6, true, 182), (7, true, 182), (8, true, 182), (9, true, 182), (10, true, 182), (11, true, 56), (12, true, 56), (13, true, 78), (14, true, 26), (15, true, 26), (16, true, 78), (17, true, 104), (18, true, 56), (19, true, 56), (20, true, 56), (21, true, 56), (22, true, 28), (23, true, 14), (24, true, 14), (25, true, 182), (26, true, 2296), (29, true, 182), (30, true, 2478), (31, true, 182), (32, true, 56), (33, true, 104), (34, true, 104), (35, true, 52), (36, true, 52), (37, true, 56), (38, true, 56), (39, true, 56), (40, true, 56), (41, true, 238), (42, true, 104), (43, true, 104), (44, true, 104), (45, true, 56), (46, true, 56), (47, true, 56), (48, true, 56), (49, true, 238), (50, true, 156), (51, true, 130), (52, true, 56), (53, true, 130), (54, true, 78), (55, true, 78), (56, true, 26), (57, true, 78), (58, true, 182), (59, true, 26), (60, true, 26), (61, true, 56), (62, true, 56), (63, true, 238), (64, true, 56), (65, true, 56), (66, true, 42), (67, true, 126), (68, true, 70), (69, true, 56), (70, true, 238), (71, true, 238), (72, true, 13), (73, true, 56), (74, true, 22), (75, true, 182), (76, true, 2478), (77, true, 182), (78, true, 182), (79, true, 26), (80, false, 2296), (85, true, 182), (86, true, 2660)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t6_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t6_leaf21 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t6_sparse10)
    (cert := [(26, true, 1), (27, true, 1), (28, true, 1), (76, true, 1), (80, false, 1), (84, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t6_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
