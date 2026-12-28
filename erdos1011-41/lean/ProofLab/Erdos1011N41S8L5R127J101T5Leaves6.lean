import ProofLab.Erdos1011N41S8L5R127J101T5Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J101t5_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 5 ++ [⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(325, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 5 ++ [⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(325, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J101t5_sparse6)
    (cert := [(0, true, 654), (1, true, 336), (2, true, 514), (3, true, 422), (4, true, 76), (5, true, 92), (6, true, 84), (7, true, 104), (8, true, 92), (9, true, 562), (10, true, 56), (11, true, 28), (12, true, 28), (13, true, 104), (14, true, 120), (15, true, 84), (16, true, 458), (17, true, 28), (18, true, 458), (19, true, 112), (20, true, 282), (21, true, 120), (22, true, 56), (23, true, 458), (24, true, 550), (25, true, 140), (26, true, 36), (27, true, 112), (28, true, 64), (29, true, 28), (30, true, 56), (31, true, 28), (32, true, 36), (33, true, 54), (34, true, 86), (35, true, 64), (36, true, 28), (37, true, 514), (38, true, 590), (39, true, 590), (40, true, 458), (41, true, 64), (42, true, 140), (43, true, 78), (44, true, 14), (45, true, 28), (46, true, 56), (47, true, 28), (48, true, 229), (49, true, 634), (50, true, 606), (51, true, 578), (52, true, 606), (53, true, 682), (54, true, 458), (55, true, 76), (56, true, 36), (57, true, 28), (58, true, 28), (59, true, 28), (60, true, 56), (61, true, 28), (62, true, 28), (63, true, 28), (64, true, 28), (65, true, 28), (66, true, 28), (67, true, 56), (68, true, 28), (69, true, 56), (70, true, 28), (71, true, 28), (72, true, 28), (73, true, 28), (74, true, 28), (75, true, 28), (76, true, 232), (78, true, 1694), (79, true, 28), (80, true, 562)])
    (bcert := [(1252, false, 28), (1253, false, 28), (1254, false, 28), (1256, false, 28), (1260, false, 28), (1268, false, 28), (1284, false, 28), (1285, false, 28), (1286, false, 28), (1316, false, 28), (1318, false, 28), (1320, false, 28)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J101t5_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
