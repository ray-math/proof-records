import ProofLab.Erdos1011N41S8L7R127J21T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R127J21t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 2 ++ [⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 2 ++ [⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R127J21t2_sparse3)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (16, true, 2), (18, true, 2), (19, true, 2), (20, true, 10), (23, true, 2), (25, true, 2), (26, true, 2), (27, true, 2), (29, true, 2), (32, true, 2), (33, true, 2), (34, true, 2), (37, true, 2), (40, true, 2), (44, true, 1), (57, false, 2), (59, true, 2), (60, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R127J21t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R127J21t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 2 ++ [⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 2 ++ [⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R127J21t2_sparse3)
    (cert := [(0, true, 64), (3, true, 16), (5, true, 2), (6, true, 12), (7, true, 36), (8, true, 6), (10, true, 6), (11, true, 64), (12, true, 30), (13, true, 2), (14, true, 2), (15, true, 58), (16, true, 86), (17, true, 4), (18, true, 6), (19, true, 2), (21, true, 62), (22, true, 2), (24, true, 4), (25, true, 2), (26, true, 60), (28, true, 2), (30, true, 2), (31, true, 2), (33, true, 2), (35, true, 2), (36, true, 36), (38, true, 2), (39, true, 2), (41, true, 4), (42, true, 4), (43, true, 36), (44, true, 1), (45, true, 40), (46, true, 2), (47, true, 4), (48, true, 28), (49, true, 32), (50, true, 32), (51, true, 10), (52, true, 2), (53, true, 28), (54, true, 18), (55, true, 4), (56, true, 58), (57, false, 86), (58, true, 58), (59, true, 6), (60, true, 60)])
    (bcert := [(1252, false, 28), (1253, false, 28), (1254, false, 28), (1256, false, 28), (1257, false, 28), (1260, false, 28), (1261, false, 26), (1262, false, 28), (1268, false, 28), (1284, false, 28), (1285, false, 26), (1286, false, 24), (1288, false, 26), (1289, false, 26), (1292, false, 24), (1293, false, 22), (1294, false, 24), (1316, false, 28), (1318, false, 28), (1324, false, 28), (1326, false, 28)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R127J21t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
