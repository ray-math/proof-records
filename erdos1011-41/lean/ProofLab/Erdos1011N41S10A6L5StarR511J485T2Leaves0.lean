import ProofLab.Erdos1011N41S10A6L5StarR511J485T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R511J485t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 485 2 ++ [⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], some (1 : Int), none⟩, ⟨[(536, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 485 2 ++ [⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], some (1 : Int), none⟩, ⟨[(536, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R511J485t2_sparse0)
    (cert := [(0, true, 472), (1, true, 472), (2, true, 472), (3, true, 472), (4, true, 472), (5, true, 472), (6, true, 908), (7, true, 908), (9, true, 206), (10, true, 188), (11, true, 170), (12, true, 170), (16, true, 926), (17, true, 926), (18, true, 454), (19, true, 18), (20, true, 1816), (21, true, 926), (22, true, 2043), (23, true, 1607), (24, true, 227), (25, true, 1589), (26, true, 206), (27, true, 28), (28, true, 160), (29, true, 132), (30, true, 38), (31, true, 76), (32, true, 94), (33, true, 174), (34, true, 14), (35, true, 206), (36, true, 128), (37, true, 60), (38, true, 170), (39, true, 38), (40, true, 132), (41, true, 188), (42, true, 206), (43, true, 128), (44, true, 60), (45, true, 170), (46, true, 170), (47, true, 188), (48, true, 206), (49, true, 188), (50, true, 170), (51, true, 170), (52, true, 188), (53, true, 206), (54, true, 188), (55, true, 110), (56, true, 96), (57, true, 110), (58, true, 78), (59, true, 188), (60, true, 170), (61, true, 48), (62, true, 18), (63, true, 472), (64, true, 472), (65, true, 472), (66, true, 472), (67, true, 266), (68, true, 472), (69, true, 472), (70, true, 472), (71, true, 472), (72, true, 472), (73, true, 472), (74, true, 472), (75, true, 472), (76, true, 472), (77, true, 472), (86, false, 188)])
    (bcert := [(102, false, 454), (108, false, 454), (116, false, 454)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R511J485t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R511J485t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 485 2 ++ [⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], some (1 : Int), none⟩, ⟨[(536, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 485 2 ++ [⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], some (1 : Int), none⟩, ⟨[(536, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R511J485t2_sparse0)
    (cert := [(8, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (72, true, 1), (73, true, 1), (76, true, 1), (79, false, 1), (86, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R511J485t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
