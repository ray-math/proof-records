import ProofLab.Erdos1011N41S8L7R119J21T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R119J21t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 2 ++ [⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(141, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(137, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 2 ++ [⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(141, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(137, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R119J21t2_sparse1)
    (cert := [(0, true, 1), (1, true, 3), (2, true, 2), (3, true, 3), (5, true, 3), (6, true, 3), (7, true, 2), (11, true, 7), (12, true, 1), (13, true, 2), (17, true, 1), (18, true, 1), (19, true, 1), (20, true, 3), (23, true, 1), (24, true, 1), (25, true, 2), (26, true, 1), (28, true, 2), (30, false, 7), (32, true, 2), (33, false, 2)])
    (bcert := [(1132, false, 1), (1133, false, 1), (1134, false, 1), (1164, false, 1), (1165, false, 1), (1166, false, 1), (1196, false, 1), (1198, false, 1), (1252, false, 3), (1253, false, 3), (1254, false, 3), (1256, false, 3), (1257, false, 3), (1260, false, 1), (1262, false, 1), (1268, false, 3), (1269, false, 3), (1272, false, 3), (1273, false, 3), (1284, false, 3), (1285, false, 2), (1286, false, 3), (1292, false, 1), (1294, false, 1), (1316, false, 3), (1318, false, 1), (1320, false, 3), (1332, false, 3), (1336, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R119J21t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R119J21t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 2 ++ [⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(141, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(137, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 2 ++ [⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(141, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(137, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R119J21t2_sparse1)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 1), (4, true, 1), (5, true, 1), (6, true, 3), (7, true, 1), (8, true, 3), (9, true, 1), (10, true, 2), (11, true, 3), (12, true, 1), (14, true, 1), (15, true, 1), (16, true, 1), (19, true, 1), (20, true, 1), (21, true, 1), (22, true, 1), (25, true, 1), (26, true, 1), (27, true, 1), (29, true, 1), (30, false, 3), (31, false, 2), (33, true, 4)])
    (bcert := [(1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1257, false, 1), (1268, false, 1), (1284, false, 1), (1286, false, 1), (1316, false, 1), (1318, false, 1), (1332, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R119J21t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
