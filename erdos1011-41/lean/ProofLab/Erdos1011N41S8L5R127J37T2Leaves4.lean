import ProofLab.Erdos1011N41S8L5R127J37T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t2_sparse4)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 6), (4, true, 4), (5, true, 8), (7, true, 4), (8, true, 4), (9, true, 1), (13, true, 4), (14, true, 4), (15, true, 4), (16, true, 14), (17, true, 10), (22, true, 4), (23, true, 3), (24, true, 1), (25, true, 3), (26, true, 1), (27, true, 1), (28, true, 3), (29, true, 2), (30, true, 1), (31, true, 1), (32, true, 2), (33, true, 3), (36, true, 3), (37, true, 2), (38, true, 2), (41, true, 2), (43, true, 1), (44, true, 1), (45, true, 2), (47, true, 4), (51, true, 1), (52, true, 1), (54, true, 9), (55, true, 4), (56, true, 4), (67, false, 4), (68, true, 4), (69, true, 4), (70, true, 4), (71, true, 14), (73, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(197, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(197, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t2_sparse4)
    (cert := [(0, true, 8), (1, true, 17), (3, true, 18), (5, true, 27), (6, true, 1), (7, true, 25), (8, true, 24), (9, true, 1), (10, true, 1), (11, true, 2), (12, true, 1), (14, true, 22), (15, true, 27), (18, true, 26), (19, true, 27), (20, true, 1), (21, true, 2), (22, true, 24), (23, true, 19), (24, true, 1), (25, true, 19), (26, true, 7), (27, true, 7), (28, true, 19), (29, true, 14), (30, true, 1), (31, true, 1), (32, true, 2), (33, true, 23), (34, true, 1), (35, true, 1), (36, true, 19), (37, true, 14), (38, true, 14), (39, true, 1), (40, true, 4), (41, true, 10), (42, true, 3), (43, true, 6), (44, true, 5), (45, true, 9), (46, true, 6), (48, true, 20), (49, true, 1), (50, true, 1), (51, true, 7), (52, true, 1), (53, true, 4), (54, true, 8), (55, true, 27), (56, true, 24), (57, true, 1), (58, true, 1), (59, true, 1), (60, true, 1), (61, true, 1), (62, true, 1), (63, true, 1), (64, true, 1), (65, true, 1), (66, true, 1), (68, true, 22), (69, true, 27), (70, true, 24), (72, false, 2), (73, true, 53)])
    (bcert := [(1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1260, false, 1), (1262, false, 1), (1268, false, 1), (1270, false, 1), (1284, false, 1), (1288, false, 1), (1316, false, 1), (1320, false, 1), (1348, false, 1), (1352, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
