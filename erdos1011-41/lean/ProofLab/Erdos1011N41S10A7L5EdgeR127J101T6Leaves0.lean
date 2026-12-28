import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T6Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t6_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 6 ++ [⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 6 ++ [⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t6_sparse0)
    (cert := [(2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (8, true, 12), (9, true, 12), (10, true, 12), (11, true, 18), (12, true, 12), (13, true, 12), (14, true, 12), (15, true, 12), (16, true, 12), (17, true, 12), (18, true, 210), (19, true, 12), (20, true, 6), (21, true, 12), (22, true, 2), (23, true, 2), (24, true, 2), (26, true, 12), (27, true, 12), (28, true, 6), (30, true, 198), (34, true, 2), (37, true, 2), (38, true, 2), (39, true, 30), (41, true, 2), (42, true, 2), (44, true, 2), (45, true, 30), (47, true, 12), (48, true, 10), (49, true, 10), (51, true, 10), (52, true, 12), (53, true, 10), (55, true, 10), (56, true, 12), (57, true, 8), (58, true, 2), (60, true, 30), (61, true, 30), (64, true, 30), (65, true, 12), (66, true, 6), (67, true, 12), (70, true, 60), (74, true, 2), (77, true, 13), (79, true, 198), (80, true, 12), (81, true, 12), (83, false, 198)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t6_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t6_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 6 ++ [⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 6 ++ [⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t6_sparse0)
    (cert := [(0, true, 24), (1, true, 24), (4, true, 24), (7, true, 24), (8, true, 24), (9, true, 24), (10, true, 24), (11, true, 8), (12, true, 24), (13, true, 24), (14, true, 24), (15, true, 48), (16, true, 24), (17, true, 24), (18, true, 24), (19, true, 24), (22, true, 16), (23, true, 16), (24, true, 8), (25, true, 8), (27, true, 11), (29, true, 24), (31, true, 24), (32, true, 8), (33, true, 8), (35, true, 8), (36, true, 8), (38, true, 16), (40, true, 11), (41, true, 16), (42, true, 16), (43, true, 16), (46, true, 11), (47, true, 16), (48, true, 8), (50, true, 24), (52, true, 24), (54, true, 24), (55, true, 16), (57, true, 32), (59, true, 11), (62, true, 11), (63, true, 11), (66, true, 11), (68, true, 13), (69, true, 2), (71, true, 24), (72, true, 2), (73, true, 2), (75, true, 11), (76, true, 5), (78, true, 24), (80, true, 24), (81, true, 24), (82, true, 24), (83, true, 24), (84, false, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t6_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
