import ProofLab.Erdos1011N41S10A6L5StarR511J485T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R511J485t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 485 2 ++ [⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], some (1 : Int), none⟩, ⟨[(536, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 485 2 ++ [⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], some (1 : Int), none⟩, ⟨[(536, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R511J485t2_sparse2)
    (cert := [(6, true, 1), (10, true, 1), (11, true, 1), (12, true, 1), (79, true, 1), (80, true, 1), (81, true, 1), (87, false, 1), (88, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R511J485t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R511J485t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 485 2 ++ [⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], some (1 : Int), none⟩, ⟨[(536, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 485 2 ++ [⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], some (1 : Int), none⟩, ⟨[(536, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R511J485t2_sparse2)
    (cert := [(0, true, 172), (1, true, 172), (2, true, 172), (3, true, 252), (4, true, 252), (5, true, 540), (7, true, 172), (8, true, 712), (9, true, 712), (13, true, 154), (14, true, 108), (15, true, 22), (16, true, 20), (17, true, 20), (18, true, 62), (19, true, 108), (20, true, 298), (21, true, 298), (22, true, 126), (23, true, 46), (24, true, 504), (25, true, 298), (26, true, 567), (27, true, 487), (28, true, 63), (29, true, 441), (30, true, 82), (31, true, 72), (32, true, 108), (33, true, 62), (34, true, 62), (35, true, 108), (36, true, 154), (37, true, 108), (38, true, 26), (39, true, 36), (40, true, 60), (41, true, 2), (42, true, 108), (43, true, 90), (44, true, 64), (45, true, 64), (46, true, 44), (47, true, 62), (48, true, 62), (49, true, 108), (50, true, 18), (51, true, 136), (52, true, 108), (53, true, 62), (54, true, 14), (55, true, 48), (56, true, 108), (57, true, 154), (58, true, 108), (59, true, 36), (60, true, 100), (61, true, 18), (62, true, 44), (63, true, 64), (64, true, 108), (65, true, 22), (66, true, 18), (67, true, 46), (68, true, 172), (69, true, 18), (70, true, 172), (71, true, 172), (72, true, 172), (73, true, 172), (74, true, 172), (75, true, 172), (76, true, 172), (77, true, 712), (78, true, 712), (79, true, 172), (80, true, 172), (81, true, 712), (82, true, 172), (84, false, 540), (87, true, 1596)])
    (bcert := [(102, false, 126), (108, false, 126), (116, false, 126)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R511J485t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
