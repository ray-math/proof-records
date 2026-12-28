import ProofLab.Erdos1011N41S8L5R237J101T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R237J101t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 237 101 2 ++ [⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 237 101 2 ++ [⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R237J101t2_sparse1)
    (cert := [(0, true, 9), (1, true, 16), (2, true, 5), (3, true, 16), (4, true, 16), (5, true, 16), (6, true, 16), (7, true, 16), (8, true, 16), (9, true, 16), (10, true, 4), (11, true, 16), (12, true, 16), (13, true, 25), (14, true, 4), (15, true, 4), (16, true, 4), (17, true, 4), (18, true, 5), (19, true, 4), (20, true, 4), (21, true, 5), (22, true, 16), (23, true, 4), (24, true, 4), (25, true, 16), (26, true, 5), (27, true, 11), (28, true, 2), (29, true, 3), (30, true, 8), (31, true, 25), (32, true, 25), (33, true, 25), (34, true, 25), (35, true, 25), (36, true, 16), (37, true, 14), (38, true, 5), (39, true, 5), (40, true, 5), (41, true, 5), (42, true, 9), (43, true, 4), (44, true, 5), (45, true, 1), (46, true, 16)])
    (bcert := [(1126, false, 9), (1134, false, 9), (1140, false, 5), (1144, false, 5), (1158, false, 9), (1172, false, 5), (1176, false, 5), (1190, false, 9), (1204, false, 5), (1208, false, 5), (1222, false, 9), (1236, false, 5), (1240, false, 5), (1254, false, 9), (1262, false, 9), (1268, false, 5), (1286, false, 4), (1318, false, 4), (1350, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R237J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
