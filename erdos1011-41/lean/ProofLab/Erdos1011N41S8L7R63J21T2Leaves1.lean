import ProofLab.Erdos1011N41S8L7R63J21T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R63J21t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 63 21 2 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(137, (1 : Int))], some (1 : Int), none⟩, ⟨[(142, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 63 21 2 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(137, (1 : Int))], some (1 : Int), none⟩, ⟨[(142, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R63J21t2_sparse1)
    (cert := [(0, true, 2), (2, true, 2), (6, true, 1), (7, true, 2), (8, true, 1), (12, true, 2), (21, true, 2), (27, true, 1), (30, true, 1), (32, true, 3), (35, true, 1), (36, true, 2), (37, true, 1), (38, true, 1), (40, true, 1), (43, true, 2), (45, true, 2)])
    (bcert := [(1188, false, 1), (1190, false, 1), (1192, false, 1), (1196, false, 1), (1198, false, 1), (1204, false, 1), (1208, false, 1), (1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1257, false, 2), (1260, false, 2), (1262, false, 2), (1268, false, 2), (1269, false, 2), (1270, false, 1), (1272, false, 2), (1273, false, 2), (1284, false, 2), (1286, false, 2), (1292, false, 2), (1294, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R63J21t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R63J21t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 63 21 2 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(137, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 63 21 2 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(137, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R63J21t2_sparse1)
    (cert := [(0, true, 18), (1, true, 4), (2, true, 11), (3, true, 4), (4, true, 4), (5, true, 4), (6, true, 13), (7, true, 12), (8, true, 10), (9, true, 2), (10, true, 11), (11, true, 10), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 4), (19, true, 2), (20, true, 2), (21, true, 19), (22, true, 3), (23, true, 3), (24, true, 3), (25, true, 3), (26, true, 4), (28, true, 4), (29, true, 2), (30, true, 12), (31, true, 4), (32, true, 12), (33, true, 2), (34, true, 2), (36, true, 12), (39, true, 6), (41, true, 8), (42, true, 1), (43, true, 19), (44, true, 21)])
    (bcert := [(1252, false, 12), (1253, false, 12), (1254, false, 12), (1256, false, 12), (1257, false, 11), (1260, false, 12), (1262, false, 12), (1268, false, 12), (1269, false, 11), (1270, false, 12), (1272, false, 12), (1273, false, 11), (1284, false, 12), (1285, false, 4), (1286, false, 6), (1288, false, 3), (1289, false, 3), (1292, false, 6), (1294, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R63J21t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
