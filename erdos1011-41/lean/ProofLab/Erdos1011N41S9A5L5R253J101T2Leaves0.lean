import ProofLab.Erdos1011N41S9A5L5R253J101T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R253J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R253J101t2_sparse0)
    (cert := [(4, true, 27), (5, true, 12), (6, true, 23), (7, true, 23), (8, true, 15), (9, true, 4), (10, true, 4), (11, true, 69), (12, true, 4), (13, true, 4), (14, true, 23), (15, true, 23), (16, true, 19), (17, true, 27), (18, true, 4), (19, true, 1), (20, true, 3), (21, true, 4), (22, true, 4), (24, true, 4), (25, true, 4), (26, true, 4), (27, true, 4), (28, true, 2), (29, true, 2), (31, true, 4), (32, true, 4), (33, true, 86), (34, true, 449), (36, true, 4), (37, true, 27), (38, true, 38), (39, true, 27), (40, true, 42), (41, true, 8), (42, true, 42), (43, true, 4), (45, true, 96), (46, true, 4), (48, true, 4), (50, true, 96), (51, true, 3), (52, true, 1), (53, true, 96), (54, true, 23), (55, true, 23), (56, true, 23), (57, true, 23), (58, true, 92), (62, true, 188), (63, true, 4), (65, true, 46), (66, true, 46), (68, true, 4), (69, true, 19), (70, true, 19), (71, true, 4), (74, true, 4), (75, true, 4), (77, true, 4), (80, true, 4), (82, true, 4), (84, true, 3), (85, true, 1), (86, true, 46), (87, true, 4), (88, true, 27), (90, true, 27), (91, true, 23), (92, true, 4), (93, false, 86), (94, false, 449)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R253J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R253J101t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R253J101t2_sparse0)
    (cert := [(0, true, 1), (1, true, 2), (2, true, 5), (3, true, 1), (4, true, 5), (5, true, 3), (6, true, 4), (7, true, 4), (8, true, 2), (9, true, 1), (10, true, 1), (11, true, 4), (12, true, 1), (13, true, 1), (14, true, 4), (15, true, 4), (18, true, 1), (19, true, 1), (21, true, 1), (22, true, 1), (23, true, 1), (25, true, 1), (26, true, 1), (27, true, 1), (29, true, 1), (30, true, 1), (32, true, 1), (33, true, 56), (35, true, 4), (36, true, 1), (38, true, 3), (39, true, 5), (40, true, 4), (42, true, 4), (43, true, 1), (44, true, 9), (47, true, 1), (48, true, 1), (49, true, 9), (52, true, 1), (53, true, 9), (54, true, 4), (55, true, 4), (59, true, 4), (60, true, 4), (61, true, 17), (64, true, 1), (65, true, 3), (66, true, 5), (67, true, 1), (72, true, 1), (73, true, 1), (76, true, 1), (78, true, 1), (79, true, 1), (81, true, 1), (83, true, 1), (86, true, 4), (87, true, 4), (88, true, 5), (89, true, 5), (90, true, 5), (91, true, 4), (92, true, 1), (93, false, 56), (94, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R253J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
