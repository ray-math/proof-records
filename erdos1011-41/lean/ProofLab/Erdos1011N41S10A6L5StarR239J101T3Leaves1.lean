import ProofLab.Erdos1011N41S10A6L5StarR239J101T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R239J101t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R239J101t3_sparse1)
    (cert := [(0, true, 78), (1, true, 78), (2, true, 78), (7, true, 78), (8, true, 78), (9, true, 910), (10, true, 78), (11, true, 78), (12, true, 78), (13, true, 52), (14, true, 74), (15, true, 4), (16, true, 78), (17, true, 78), (18, true, 52), (19, true, 74), (20, true, 70), (21, true, 4), (22, true, 78), (23, true, 26), (24, true, 26), (25, true, 52), (26, true, 78), (27, true, 130), (28, true, 832), (30, true, 78), (32, true, 74), (33, true, 74), (36, true, 130), (37, true, 78), (38, true, 26), (39, true, 26), (40, true, 78), (42, true, 52), (46, true, 260), (48, true, 74), (49, true, 8), (50, true, 66), (51, true, 4), (52, true, 4), (53, true, 66), (54, true, 74), (56, true, 74), (57, true, 74), (61, true, 204), (62, true, 74), (64, true, 204), (66, true, 52), (67, true, 78), (70, true, 260), (75, true, 130), (76, true, 37), (77, true, 28), (78, true, 78), (79, true, 78), (80, true, 78), (81, true, 78), (82, true, 78), (84, true, 130), (85, false, 832)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R239J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R239J101t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R239J101t3_sparse1)
    (cert := [(0, true, 63), (1, true, 45), (3, true, 63), (4, true, 63), (5, true, 18), (6, true, 81), (7, true, 126), (8, true, 126), (9, true, 126), (10, true, 63), (11, true, 126), (12, true, 126), (14, true, 90), (15, true, 36), (16, true, 126), (17, true, 42), (18, true, 84), (19, true, 18), (21, true, 18), (23, true, 56), (24, true, 70), (26, true, 108), (27, true, 126), (29, true, 126), (30, true, 126), (31, true, 18), (34, true, 18), (35, true, 126), (38, true, 126), (40, true, 108), (41, true, 18), (43, true, 98), (44, true, 140), (45, true, 14), (47, true, 18), (49, true, 18), (51, true, 18), (55, true, 18), (56, true, 18), (58, true, 18), (59, true, 72), (60, true, 72), (62, true, 18), (63, true, 108), (65, true, 36), (66, true, 70), (68, true, 56), (69, true, 14), (70, true, 14), (71, true, 140), (72, true, 84), (73, true, 14), (74, true, 140), (76, true, 9), (77, true, 54), (78, true, 126), (79, true, 126), (80, true, 126), (81, true, 126), (82, true, 126), (84, true, 108), (85, true, 126)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R239J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
