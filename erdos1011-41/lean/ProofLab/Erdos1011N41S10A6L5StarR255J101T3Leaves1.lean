import ProofLab.Erdos1011N41S10A6L5StarR255J101T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J101t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J101t3_sparse1)
    (cert := [(0, true, 10), (3, true, 10), (5, true, 10), (6, true, 5), (7, true, 5), (8, true, 10), (9, true, 10), (10, true, 5), (12, true, 5), (13, true, 5), (14, true, 10), (15, true, 10), (16, true, 5), (17, true, 20), (18, true, 10), (19, true, 10), (20, true, 10), (21, true, 10), (22, true, 10), (23, true, 10), (24, true, 180), (26, true, 30), (28, true, 14), (29, true, 14), (30, true, 2), (31, true, 14), (32, true, 14), (33, true, 2), (34, true, 4), (35, true, 4), (36, true, 10), (37, true, 20), (41, true, 30), (42, true, 10), (43, true, 10), (44, true, 10), (46, true, 30), (48, true, 30), (50, true, 60), (52, true, 10), (53, true, 10), (54, true, 10), (57, true, 15), (58, true, 10), (59, true, 10), (61, true, 10), (65, false, 10), (67, false, 180)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J101t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J101t3_sparse1)
    (cert := [(1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (6, true, 10), (8, true, 10), (11, true, 5), (12, true, 5), (13, true, 5), (14, true, 10), (15, true, 10), (16, true, 5), (17, true, 20), (18, true, 10), (19, true, 10), (20, true, 10), (21, true, 10), (22, true, 10), (23, true, 10), (25, true, 180), (27, true, 30), (28, true, 14), (29, true, 14), (30, true, 2), (31, true, 10), (32, true, 10), (33, true, 10), (36, true, 10), (37, true, 20), (38, true, 10), (39, true, 10), (40, true, 10), (45, true, 30), (47, true, 30), (49, true, 30), (51, true, 60), (52, true, 14), (53, true, 14), (54, true, 2), (55, true, 4), (56, true, 4), (57, true, 15), (58, true, 10), (60, true, 10), (61, true, 10), (65, false, 10), (68, false, 180)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
