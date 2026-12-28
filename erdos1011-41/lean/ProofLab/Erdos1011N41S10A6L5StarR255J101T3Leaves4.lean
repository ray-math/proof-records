import ProofLab.Erdos1011N41S10A6L5StarR255J101T3Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J101t3_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J101t3_sparse4)
    (cert := [(2, true, 8), (3, true, 8), (4, true, 8), (5, true, 8), (7, true, 8), (8, true, 8), (11, true, 4), (12, true, 4), (13, true, 4), (14, true, 8), (15, true, 8), (16, true, 4), (17, true, 10), (18, true, 6), (19, true, 2), (21, true, 8), (22, true, 8), (23, true, 8), (24, true, 2), (25, true, 4), (26, true, 8), (27, true, 108), (30, true, 18), (32, true, 8), (33, true, 8), (34, true, 2), (35, true, 8), (36, true, 8), (37, true, 2), (38, true, 8), (39, true, 8), (40, true, 2), (43, true, 18), (44, true, 4), (45, true, 8), (46, true, 6), (47, true, 18), (49, true, 18), (51, true, 36), (53, true, 8), (54, true, 8), (55, true, 2), (56, true, 9), (57, true, 8), (59, true, 8), (60, true, 8), (62, true, 4), (63, true, 8), (67, false, 108)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J101t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J101t3_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J101t3_sparse4)
    (cert := [(0, true, 4), (1, true, 8), (2, true, 8), (4, true, 4), (6, true, 4), (8, true, 8), (9, true, 8), (10, true, 4), (11, true, 8), (14, true, 8), (15, true, 8), (16, true, 8), (17, true, 10), (19, true, 8), (20, true, 6), (21, true, 2), (22, true, 8), (23, true, 2), (24, true, 8), (26, true, 8), (28, true, 4), (29, true, 108), (31, true, 18), (32, true, 8), (33, true, 8), (34, true, 2), (35, true, 8), (36, true, 8), (37, true, 2), (38, true, 8), (39, true, 8), (40, true, 2), (41, true, 8), (42, true, 8), (43, true, 2), (46, true, 18), (48, true, 18), (50, true, 18), (52, true, 36), (53, true, 8), (54, true, 8), (55, true, 2), (56, true, 9), (57, true, 8), (58, true, 8), (60, true, 8), (63, true, 8), (67, true, 4), (69, false, 108)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J101t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
