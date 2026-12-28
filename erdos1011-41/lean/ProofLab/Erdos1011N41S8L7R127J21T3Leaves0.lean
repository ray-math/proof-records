import ProofLab.Erdos1011N41S8L7R127J21T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R127J21t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 3 ++ [⟨[(168, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 3 ++ [⟨[(168, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R127J21t3_sparse0)
    (cert := [(1, true, 1), (5, true, 1), (6, true, 1), (7, true, 1), (8, true, 1), (9, true, 1), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (16, true, 3), (19, true, 7), (21, true, 1), (22, true, 2), (24, true, 1), (27, true, 2), (30, true, 1), (31, true, 1), (32, true, 4), (35, true, 1), (38, true, 1), (42, true, 1), (48, true, 1), (50, true, 1), (54, true, 1), (71, false, 3), (72, false, 7)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R127J21t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R127J21t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 3 ++ [⟨[(168, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 3 ++ [⟨[(168, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R127J21t3_sparse0)
    (cert := [(0, true, 227), (2, true, 164), (3, true, 44), (4, true, 304), (5, true, 252), (6, true, 80), (7, true, 236), (8, true, 248), (9, true, 224), (10, true, 248), (11, true, 224), (12, true, 232), (13, true, 1), (15, true, 60), (16, true, 656), (17, true, 20), (18, true, 36), (20, true, 236), (21, true, 212), (23, true, 1), (24, true, 212), (25, true, 24), (26, true, 4), (28, true, 1), (29, true, 44), (31, true, 1), (33, true, 211), (34, true, 210), (35, true, 212), (36, true, 12), (37, true, 4), (38, true, 12), (39, true, 4), (40, true, 60), (41, true, 4), (42, true, 212), (43, true, 4), (44, true, 36), (45, true, 4), (46, true, 4), (47, true, 44), (48, true, 48), (49, true, 2), (51, true, 1), (52, true, 207), (53, true, 272), (54, true, 188), (55, true, 24), (56, true, 24), (57, true, 44), (58, true, 12), (59, true, 12), (60, true, 60), (61, true, 36), (62, true, 44), (63, true, 48), (64, true, 20), (65, true, 24), (66, true, 24), (67, true, 12), (68, true, 4), (69, true, 24), (70, true, 12), (71, false, 656), (72, true, 236)])
    (bcert := [(1252, false, 24), (1253, false, 24), (1254, false, 24), (1256, false, 24), (1257, false, 12), (1260, false, 24), (1262, false, 24), (1268, false, 24), (1269, false, 12), (1284, false, 24), (1316, false, 24)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R127J21t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
