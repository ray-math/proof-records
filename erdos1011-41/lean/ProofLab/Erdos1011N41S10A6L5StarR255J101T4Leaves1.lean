import ProofLab.Erdos1011N41S10A6L5StarR255J101T4Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J101t4_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 4 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 4 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J101t4_sparse1)
    (cert := [(0, true, 182), (2, true, 182), (4, true, 182), (6, true, 182), (7, true, 182), (8, true, 126), (10, true, 182), (11, true, 7), (12, true, 133), (13, true, 49), (14, true, 182), (15, true, 182), (16, true, 49), (17, true, 140), (18, true, 182), (19, true, 182), (20, true, 182), (21, true, 28), (22, true, 28), (23, true, 28), (24, true, 32), (26, true, 28), (27, true, 182), (28, true, 28), (29, true, 28), (30, true, 28), (31, true, 364), (32, true, 32), (34, true, 28), (35, true, 182), (39, true, 154), (40, true, 98), (41, true, 98), (42, true, 154), (43, true, 154), (44, true, 42), (45, true, 56), (46, true, 154), (47, true, 154), (48, true, 42), (49, true, 56), (50, true, 32), (53, true, 32), (54, true, 32), (56, true, 32), (58, true, 86), (59, true, 182), (60, true, 86), (62, true, 98), (63, true, 252), (65, true, 56), (66, true, 56), (67, true, 28), (68, true, 56), (69, true, 28), (70, true, 28), (72, true, 32), (73, true, 101), (75, true, 182), (76, true, 182), (78, true, 182), (80, true, 182), (81, false, 182), (82, true, 364)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J101t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J101t4_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 4 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 4 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J101t4_sparse1)
    (cert := [(0, true, 7), (1, true, 7), (3, true, 14), (4, true, 14), (5, true, 7), (6, true, 7), (7, true, 14), (8, true, 7), (9, true, 14), (12, true, 7), (13, true, 7), (14, true, 14), (15, true, 14), (16, true, 7), (17, true, 14), (20, true, 14), (25, true, 6), (27, true, 14), (33, true, 6), (36, true, 14), (37, true, 14), (38, true, 14), (39, true, 14), (40, true, 14), (42, true, 14), (43, true, 14), (46, true, 14), (47, true, 14), (51, true, 6), (52, true, 2), (53, true, 4), (55, true, 6), (56, true, 4), (57, true, 2), (58, true, 14), (60, true, 6), (61, true, 14), (62, true, 14), (64, true, 14), (71, true, 3), (73, true, 11), (74, true, 14), (77, true, 14), (78, true, 14), (80, true, 14), (81, true, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J101t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
