import ProofLab.Erdos1011N41S8L5R125J101T3Sparse10

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J101t3_leaf20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(332, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(332, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J101t3_sparse10)
    (cert := [(0, true, 2), (1, true, 4), (2, true, 6), (3, true, 4), (4, true, 4), (5, true, 1), (6, true, 1), (7, true, 1), (8, true, 1), (9, true, 4), (10, true, 1), (11, true, 1), (12, true, 2), (13, true, 5), (14, true, 4), (15, true, 2), (16, true, 1), (17, true, 1), (18, true, 4), (19, true, 2), (20, true, 5), (21, true, 1), (22, true, 1), (23, true, 1), (24, true, 1), (25, true, 1), (26, true, 4), (27, true, 4), (28, true, 4), (29, true, 6), (30, true, 6), (31, true, 1), (32, true, 1), (33, true, 2), (34, true, 8), (35, true, 8), (36, true, 6), (37, true, 6), (38, true, 8), (39, true, 4), (40, true, 1), (41, true, 1), (42, true, 1), (43, true, 1), (44, true, 1), (45, true, 1), (46, true, 1), (47, true, 1), (48, true, 1), (49, true, 1), (50, true, 1), (51, true, 1), (52, true, 1), (53, true, 1), (54, true, 1), (55, true, 1), (56, true, 1), (57, true, 2), (58, true, 5), (60, true, 20), (61, true, 4)])
    (bcert := [(238, false, 4), (1126, false, 1), (1134, false, 1), (1142, false, 1), (1158, false, 1), (1190, false, 1), (1222, false, 1), (1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1260, false, 1), (1268, false, 1), (1272, false, 1), (1284, false, 1), (1285, false, 1), (1286, false, 1), (1316, false, 1), (1317, false, 1), (1318, false, 1), (1348, false, 1), (1349, false, 1), (1350, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J101t3_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
