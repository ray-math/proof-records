import ProofLab.Erdos1011N41S10A6L5StarR253J101T6Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t6_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 6 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 6 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t6_sparse0)
    (cert := [(2, true, 54), (4, true, 126), (5, true, 126), (8, true, 1134), (9, true, 126), (10, true, 126), (12, true, 252), (14, true, 126), (16, true, 126), (17, true, 252), (18, true, 126), (19, true, 126), (20, true, 72), (21, true, 126), (22, true, 252), (24, true, 42), (25, true, 154), (26, true, 56), (28, true, 252), (29, true, 1008), (32, true, 36), (33, true, 162), (36, true, 56), (37, true, 196), (38, true, 252), (39, true, 266), (40, true, 308), (41, true, 56), (42, true, 252), (45, true, 630), (48, true, 198), (50, true, 72), (51, true, 126), (52, true, 126), (53, true, 18), (54, true, 54), (55, true, 126), (56, true, 72), (57, true, 198), (61, true, 576), (63, true, 112), (64, true, 140), (65, true, 154), (66, true, 308), (67, true, 168), (68, true, 182), (69, true, 308), (70, true, 126), (71, true, 63), (72, true, 72), (73, true, 54), (74, true, 126), (75, true, 72), (76, true, 126), (77, true, 126), (78, true, 126), (80, false, 1008)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t6_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t6_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 6 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 6 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t6_sparse0)
    (cert := [(0, true, 7), (1, true, 14), (2, true, 14), (3, true, 7), (4, true, 7), (6, true, 6), (7, true, 7), (8, true, 14), (9, true, 14), (10, true, 14), (11, true, 14), (13, true, 6), (14, true, 8), (15, true, 12), (16, true, 2), (17, true, 7), (18, true, 7), (21, true, 8), (23, true, 7), (26, true, 7), (27, true, 7), (30, true, 14), (31, true, 14), (34, true, 2), (35, true, 6), (37, true, 7), (38, true, 7), (40, true, 14), (41, true, 7), (43, true, 7), (44, true, 14), (46, true, 7), (47, true, 6), (49, true, 2), (51, true, 8), (52, true, 8), (55, true, 8), (58, true, 8), (59, true, 6), (60, true, 14), (62, true, 2), (63, true, 7), (65, true, 14), (66, true, 7), (72, true, 1), (73, true, 6), (74, true, 14), (76, true, 8), (77, true, 14), (78, true, 14), (79, true, 14), (80, true, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t6_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
