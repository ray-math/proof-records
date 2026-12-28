import ProofLab.Erdos1011N41S10A4L9R471J85T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l9_R471J85t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 4 71 21 0 471 85 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 4 71 21 0 471 85 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l9_R471J85t2_sparse0)
    (cert := [(1, true, 22), (2, true, 22), (3, true, 190), (4, true, 190), (5, true, 22), (6, true, 22), (7, true, 22), (9, true, 22), (10, true, 22), (11, true, 62), (15, true, 190), (16, true, 22), (18, true, 22), (19, true, 128), (20, true, 22), (21, true, 106), (22, true, 62), (23, true, 44), (24, true, 66), (25, true, 22), (28, true, 22), (29, true, 22), (30, true, 66), (31, true, 66), (33, true, 542), (37, true, 66), (38, true, 66), (40, true, 66), (41, true, 66), (43, true, 22), (45, true, 44), (46, true, 58), (47, true, 74), (49, true, 66), (52, true, 66), (55, true, 66), (58, true, 22), (59, true, 22), (60, true, 22), (61, true, 66), (62, true, 66), (64, true, 40), (65, true, 30), (66, true, 62), (67, true, 16), (68, true, 50), (70, true, 66), (72, true, 2), (73, true, 18), (74, true, 28), (75, true, 84), (76, true, 33), (77, true, 22), (78, true, 22), (79, true, 22), (80, true, 22), (81, false, 542)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l9_R471J85t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l9_R471J85t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 4 71 21 0 471 85 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 4 71 21 0 471 85 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l9_R471J85t2_sparse0)
    (cert := [(0, true, 54), (2, true, 54), (4, true, 286), (5, true, 54), (8, true, 196), (9, true, 54), (10, true, 54), (11, true, 116), (12, true, 54), (13, true, 286), (14, true, 54), (15, true, 286), (17, true, 54), (18, true, 54), (19, true, 224), (20, true, 54), (21, true, 170), (22, true, 62), (23, true, 36), (24, true, 90), (26, true, 36), (27, true, 54), (30, true, 90), (31, true, 38), (32, true, 52), (34, true, 54), (35, true, 788), (36, true, 90), (39, true, 90), (40, true, 90), (42, true, 90), (43, true, 36), (44, true, 54), (46, true, 88), (48, true, 92), (50, true, 90), (51, true, 18), (53, true, 54), (54, true, 18), (56, true, 54), (57, true, 36), (58, true, 90), (61, true, 90), (62, true, 2), (63, true, 88), (64, true, 134), (66, true, 46), (69, true, 90), (70, true, 64), (71, true, 26), (72, true, 78), (74, true, 102), (76, true, 45), (77, true, 18), (79, true, 54), (80, true, 54), (81, true, 54), (82, false, 788)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l9_R471J85t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
