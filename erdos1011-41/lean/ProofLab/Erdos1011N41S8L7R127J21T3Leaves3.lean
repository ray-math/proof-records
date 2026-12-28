import ProofLab.Erdos1011N41S8L7R127J21T3Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R127J21t3_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 3 ++ [⟨[(168, (1 : Int))], none, some (0 : Int)⟩, ⟨[(136, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 3 ++ [⟨[(168, (1 : Int))], none, some (0 : Int)⟩, ⟨[(136, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R127J21t3_sparse3)
    (cert := [(2, true, 4), (3, true, 2), (4, true, 2), (6, true, 2), (7, true, 4), (8, true, 4), (9, true, 12), (10, true, 2), (11, true, 2), (12, true, 3), (13, true, 2), (14, true, 2), (16, true, 2), (19, true, 39), (21, true, 3), (22, true, 8), (24, true, 3), (25, true, 1), (28, true, 8), (31, true, 1), (32, true, 3), (33, true, 3), (34, true, 22), (37, true, 3), (38, true, 1), (42, true, 2), (44, true, 1), (47, true, 3), (53, true, 7), (54, true, 2), (56, true, 1), (57, true, 1), (64, true, 2), (65, true, 2), (66, false, 39)])
    (bcert := [(230, false, 4), (236, false, 4), (260, false, 4), (292, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R127J21t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R127J21t3_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 3 ++ [⟨[(168, (1 : Int))], none, some (0 : Int)⟩, ⟨[(136, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(172, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 3 ++ [⟨[(168, (1 : Int))], none, some (0 : Int)⟩, ⟨[(136, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(172, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R127J21t3_sparse3)
    (cert := [(0, true, 70), (1, true, 30), (2, true, 90), (4, true, 78), (5, true, 58), (7, true, 90), (8, true, 80), (9, true, 12), (11, true, 10), (12, true, 2), (13, true, 30), (14, true, 20), (15, true, 194), (16, true, 50), (17, true, 18), (18, true, 10), (20, true, 70), (21, true, 30), (23, true, 12), (24, true, 30), (26, true, 14), (27, true, 4), (29, true, 12), (30, true, 30), (32, true, 12), (35, true, 36), (36, true, 18), (37, true, 30), (39, true, 12), (40, true, 6), (41, true, 10), (43, true, 18), (45, true, 16), (46, true, 2), (47, true, 30), (48, true, 48), (49, true, 48), (50, true, 48), (51, true, 40), (52, true, 9), (53, true, 12), (54, true, 30), (55, true, 30), (58, true, 10), (59, true, 10), (60, true, 10), (61, true, 10), (62, true, 10), (63, true, 10), (64, true, 50), (65, true, 30), (66, true, 70), (67, false, 194), (68, false, 18)])
    (bcert := [(1252, false, 10), (1253, false, 10), (1254, false, 10), (1256, false, 10), (1260, false, 10), (1261, false, 10), (1262, false, 10), (1268, false, 10), (1272, false, 10), (1284, false, 10), (1285, false, 10), (1286, false, 10), (1292, false, 10), (1293, false, 10), (1294, false, 10), (1316, false, 10)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R127J21t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
