import ProofLab.Erdos1011N41S10A6L5StarR255J101T3Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J101t3_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J101t3_sparse7)
    (cert := [(0, true, 70), (1, true, 70), (2, true, 70), (3, true, 70), (5, true, 70), (6, true, 70), (7, true, 56), (8, true, 56), (9, true, 14), (11, true, 70), (12, true, 14), (14, true, 40), (15, true, 30), (16, true, 70), (18, true, 14), (19, true, 14), (20, true, 14), (21, true, 10), (23, true, 10), (24, true, 14), (25, true, 70), (26, true, 14), (27, true, 70), (28, true, 14), (29, true, 98), (30, true, 28), (34, true, 70), (35, true, 56), (36, true, 70), (38, true, 20), (39, true, 14), (40, true, 28), (41, true, 56), (42, true, 56), (44, true, 28), (45, true, 28), (46, true, 56), (47, true, 28), (48, true, 28), (49, true, 20), (51, true, 20), (54, true, 20), (56, true, 20), (57, true, 50), (58, true, 40), (60, true, 14), (61, true, 56), (62, true, 14), (63, true, 14), (64, true, 14), (65, true, 28), (66, true, 14), (67, true, 28), (68, true, 14), (69, true, 14), (70, true, 10), (71, true, 11), (72, true, 70), (73, true, 70), (74, true, 70), (75, true, 70), (77, true, 70), (78, true, 70), (79, true, 84), (80, false, 28), (81, true, 196)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J101t3_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J101t3_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J101t3_sparse7)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (7, true, 1), (8, true, 1), (9, true, 1), (10, true, 2), (11, true, 2), (12, true, 1), (13, true, 2), (15, true, 2), (17, true, 2), (22, true, 2), (23, true, 2), (25, true, 2), (27, true, 2), (31, true, 2), (32, true, 2), (33, true, 24), (37, true, 4), (40, true, 2), (41, true, 2), (42, true, 2), (43, true, 2), (46, true, 2), (47, true, 2), (50, true, 4), (51, true, 2), (52, true, 2), (53, true, 4), (55, true, 4), (59, true, 8), (60, true, 2), (61, true, 2), (70, true, 2), (72, true, 2), (73, true, 2), (75, true, 2), (77, true, 2), (78, true, 2), (80, true, 4), (81, false, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J101t3_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
