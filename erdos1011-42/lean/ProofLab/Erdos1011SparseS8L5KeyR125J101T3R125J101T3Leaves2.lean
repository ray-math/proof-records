import ProofLab.Erdos1011SparseS8L5KeyR125J101T3R125J101T3Sparse2

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J101t3_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 3 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 3 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J101t3_sparse2)
    (cert := [(0, true, 468), (1, true, 216), (2, true, 360), (3, true, 252), (4, true, 252), (5, true, 108), (6, true, 37), (7, true, 37), (8, true, 108), (9, true, 37), (10, true, 37), (11, true, 360), (12, true, 42), (13, true, 108), (14, true, 37), (15, true, 360), (16, true, 37), (17, true, 252), (18, true, 252), (19, true, 252), (20, true, 288), (21, true, 216), (22, true, 252), (23, true, 108), (24, true, 288), (25, true, 108), (26, true, 42), (27, true, 108), (28, true, 37), (29, true, 37), (30, true, 42), (31, true, 36), (32, true, 72), (33, true, 37), (34, true, 37), (35, true, 42), (36, true, 42), (37, true, 42), (38, true, 168), (39, true, 126), (40, true, 36), (41, true, 114), (42, true, 25), (43, true, 25), (44, true, 29), (45, true, 79), (46, true, 42), (47, true, 42), (48, true, 84), (49, true, 468), (50, true, 468), (51, true, 534), (52, true, 576), (53, true, 576), (54, true, 252), (55, true, 108), (56, true, 37), (57, true, 37), (58, true, 37), (59, true, 37), (60, true, 37), (61, true, 37), (62, true, 108), (63, true, 37), (64, true, 37), (65, true, 108), (66, true, 37), (67, true, 37), (68, true, 108), (69, true, 37), (70, true, 37), (71, true, 37), (72, true, 108), (73, true, 108), (74, true, 108), (75, true, 360), (76, true, 252), (77, true, 360), (78, true, 252)])
    (bcert := [(1126, false, 71), (1134, false, 71), (1142, false, 71), (1158, false, 71), (1190, false, 71), (1222, false, 71), (1252, false, 108), (1253, false, 108), (1254, false, 71), (1256, false, 108), (1260, false, 108), (1262, false, 71), (1268, false, 108), (1270, false, 71), (1284, false, 108), (1286, false, 71), (1288, false, 108), (1316, false, 108), (1318, false, 71), (1320, false, 108), (1348, false, 108), (1350, false, 71), (1352, false, 108)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J101t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

