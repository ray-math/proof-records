import ProofLab.Erdos1011N41S8L5R111J37T2Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J37t2_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J37t2_sparse6)
    (cert := [(0, true, 65), (2, true, 25), (3, true, 44), (4, true, 73), (5, true, 42), (6, true, 21), (7, true, 54), (8, true, 16), (9, true, 7), (10, true, 16), (11, true, 23), (12, true, 16), (13, true, 41), (15, true, 74), (16, true, 30), (17, true, 16), (18, true, 23), (19, true, 16), (20, true, 5), (21, true, 16), (22, true, 32), (23, true, 183), (24, true, 23), (25, true, 37), (27, true, 11), (28, true, 7), (29, true, 25), (30, true, 11), (31, true, 23), (32, true, 11), (33, true, 18), (34, true, 14), (35, true, 16), (36, true, 53), (37, true, 37), (38, true, 39), (39, true, 23), (40, true, 48), (43, true, 32), (44, true, 5), (45, true, 16), (46, true, 11), (47, true, 23), (48, true, 11), (49, true, 21), (51, true, 16), (52, true, 83), (53, true, 53), (54, true, 32), (55, true, 7), (56, true, 11), (57, true, 10), (58, true, 5), (59, true, 5), (60, true, 5), (61, true, 5), (62, true, 5), (63, true, 5), (64, true, 5), (65, true, 5), (66, true, 5), (67, true, 5), (68, true, 5), (69, true, 5), (70, true, 74), (71, false, 30), (72, true, 32), (73, true, 129), (74, false, 199), (75, false, 46)])
    (bcert := [(1140, false, 5), (1142, false, 5), (1144, false, 5), (1172, false, 5), (1204, false, 5), (1206, false, 5), (1252, false, 10), (1253, false, 10), (1254, false, 10), (1256, false, 10), (1257, false, 10), (1260, false, 10), (1262, false, 10), (1268, false, 5), (1270, false, 5), (1272, false, 5), (1284, false, 10), (1285, false, 5), (1286, false, 5), (1288, false, 5), (1289, false, 5), (1300, false, 5), (1316, false, 10), (1318, false, 10), (1324, false, 10), (1326, false, 10), (1332, false, 5), (1334, false, 5), (1348, false, 5), (1350, false, 5)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J37t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J37t2_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J37t2_sparse6)
    (cert := [(0, true, 3), (1, true, 2), (3, true, 2), (4, true, 2), (6, true, 1), (8, true, 1), (10, true, 1), (11, true, 1), (12, true, 1), (14, true, 2), (15, true, 5), (16, true, 3), (17, true, 1), (18, true, 1), (19, true, 1), (21, true, 1), (22, true, 2), (23, true, 6), (24, true, 1), (26, true, 1), (27, true, 2), (28, true, 2), (30, true, 1), (31, true, 1), (32, true, 1), (33, true, 1), (34, true, 1), (35, true, 1), (36, true, 3), (37, true, 1), (38, true, 2), (39, true, 1), (40, true, 2), (41, true, 1), (42, true, 2), (45, true, 1), (46, true, 1), (47, true, 1), (48, true, 1), (50, true, 1), (51, true, 1), (52, true, 6), (53, true, 3), (54, true, 2), (56, true, 1), (70, true, 5), (71, false, 3), (72, true, 2), (73, true, 6), (74, false, 7), (75, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J37t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
