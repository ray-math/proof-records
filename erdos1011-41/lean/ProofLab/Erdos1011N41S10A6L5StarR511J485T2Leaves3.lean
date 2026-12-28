import ProofLab.Erdos1011N41S10A6L5StarR511J485T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R511J485t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 485 2 ++ [⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], some (1 : Int), none⟩, ⟨[(536, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 485 2 ++ [⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], some (1 : Int), none⟩, ⟨[(536, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R511J485t2_sparse3)
    (cert := [(0, true, 124), (1, true, 124), (2, true, 124), (3, true, 180), (4, true, 180), (5, true, 332), (10, true, 124), (11, true, 456), (12, true, 456), (13, true, 110), (14, true, 76), (15, true, 2), (16, true, 40), (17, true, 42), (18, true, 76), (19, true, 214), (20, true, 214), (21, true, 90), (22, true, 34), (23, true, 360), (24, true, 214), (25, true, 405), (26, true, 349), (27, true, 45), (28, true, 315), (29, true, 28), (30, true, 68), (31, true, 14), (32, true, 76), (33, true, 42), (34, true, 42), (35, true, 76), (36, true, 110), (37, true, 48), (38, true, 28), (39, true, 4), (40, true, 38), (41, true, 42), (42, true, 28), (43, true, 48), (44, true, 96), (45, true, 14), (46, true, 76), (47, true, 42), (48, true, 42), (49, true, 76), (50, true, 110), (51, true, 76), (52, true, 42), (53, true, 42), (54, true, 28), (55, true, 48), (56, true, 28), (57, true, 82), (58, true, 36), (59, true, 40), (60, true, 96), (61, true, 14), (62, true, 76), (63, true, 20), (64, true, 56), (65, true, 21), (66, true, 7), (67, true, 34), (68, true, 124), (69, true, 124), (70, true, 14), (71, true, 124), (72, true, 124), (73, true, 124), (74, true, 124), (75, true, 124), (76, true, 124), (77, true, 456), (78, true, 456), (79, true, 124), (80, true, 124), (81, true, 456), (82, true, 124), (83, false, 332), (86, true, 1036)])
    (bcert := [(102, false, 90), (108, false, 90), (116, false, 90)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R511J485t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R511J485t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 485 2 ++ [⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], some (1 : Int), none⟩, ⟨[(536, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 485 2 ++ [⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], some (1 : Int), none⟩, ⟨[(536, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R511J485t2_sparse3)
    (cert := [(6, true, 1), (7, true, 1), (8, true, 1), (9, true, 1), (77, true, 1), (78, true, 1), (81, true, 1), (84, false, 1), (85, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R511J485t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
