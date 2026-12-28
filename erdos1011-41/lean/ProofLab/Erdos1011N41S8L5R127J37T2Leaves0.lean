import ProofLab.Erdos1011N41S8L5R127J37T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t2_sparse0)
    (cert := [(0, true, 42), (1, true, 38), (2, true, 30), (3, true, 170), (4, true, 38), (5, true, 6), (6, true, 34), (7, true, 38), (9, true, 38), (10, true, 172), (11, true, 4), (12, true, 4), (13, true, 166), (14, true, 244), (17, true, 4), (18, true, 4), (19, true, 4), (20, true, 4), (21, true, 4), (22, true, 4), (23, true, 4), (24, true, 38), (25, true, 4), (26, true, 38), (27, true, 34), (28, true, 2), (29, true, 2), (30, true, 38), (31, true, 36), (32, true, 2), (33, true, 4), (34, true, 4), (35, true, 14), (36, true, 28), (37, true, 4), (38, true, 2), (39, true, 4), (40, true, 38), (41, true, 38), (42, true, 4), (43, true, 36), (44, true, 2), (45, true, 38), (46, true, 38), (47, true, 38), (48, true, 2), (49, true, 4), (50, true, 2), (51, true, 4), (52, true, 20), (53, true, 22), (54, true, 4), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 6), (59, true, 4), (60, true, 15), (61, true, 42), (62, true, 38), (63, true, 8), (64, true, 2), (65, true, 2), (66, true, 2), (67, true, 2), (68, true, 2), (69, true, 2), (70, true, 2), (71, true, 2), (72, true, 2), (73, true, 2), (74, false, 166), (75, false, 244)])
    (bcert := [(1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1257, false, 2), (1260, false, 2), (1262, false, 2), (1268, false, 2), (1270, false, 2), (1284, false, 2), (1285, false, 2), (1288, false, 2), (1289, false, 2), (1316, false, 2), (1318, false, 2), (1324, false, 2), (1326, false, 2), (1332, false, 2), (1334, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t2_sparse0)
    (cert := [(3, true, 1), (4, true, 1), (7, true, 2), (8, true, 1), (13, true, 1), (15, true, 2), (16, true, 2), (74, false, 1), (75, true, 2), (76, false, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
