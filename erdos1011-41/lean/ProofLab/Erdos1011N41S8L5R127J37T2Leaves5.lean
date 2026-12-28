import ProofLab.Erdos1011N41S8L5R127J37T2Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t2_sparse5)
    (cert := [(0, true, 110), (1, true, 104), (3, true, 110), (4, true, 170), (5, true, 6), (6, true, 110), (7, true, 10), (8, true, 110), (11, true, 6), (17, true, 60), (21, true, 110), (22, true, 170), (23, true, 110), (24, true, 110), (27, true, 110), (36, true, 110), (37, true, 70), (39, true, 6), (40, true, 70), (42, true, 30), (43, true, 70), (45, true, 30), (47, true, 6), (49, true, 6), (51, true, 18), (52, true, 98), (57, true, 70), (59, true, 20), (60, true, 10), (63, true, 30), (66, true, 30), (69, true, 30), (70, true, 20), (72, true, 10), (76, true, 76), (83, true, 15), (85, true, 6), (86, true, 34), (88, true, 104), (89, true, 110), (106, false, 60), (108, true, 110), (109, true, 110), (110, true, 110), (111, true, 390)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t2_sparse5)
    (cert := [(0, true, 11), (2, true, 12), (4, true, 22), (6, true, 17), (9, true, 18), (10, true, 2), (11, true, 8), (12, true, 6), (13, true, 6), (14, true, 4), (15, true, 6), (16, true, 5), (18, true, 22), (19, true, 22), (20, true, 45), (25, true, 5), (26, true, 141), (28, true, 12), (29, true, 1), (30, true, 19), (31, true, 12), (32, true, 4), (33, true, 4), (34, true, 5), (35, true, 106), (37, true, 7), (38, true, 17), (40, true, 7), (41, true, 1), (42, true, 6), (43, true, 7), (44, true, 6), (46, true, 17), (48, true, 6), (49, true, 2), (50, true, 25), (53, true, 19), (54, true, 2), (55, true, 2), (56, true, 5), (57, true, 7), (58, true, 1), (60, true, 6), (61, true, 1), (62, true, 19), (64, true, 6), (65, true, 1), (67, true, 6), (68, true, 6), (71, true, 6), (73, true, 3), (74, true, 19), (75, true, 8), (77, true, 27), (78, true, 18), (79, true, 2), (80, true, 2), (81, true, 9), (82, true, 3), (84, true, 1), (87, true, 2), (88, true, 21), (89, true, 6), (90, true, 1), (91, true, 9), (92, true, 2), (93, true, 2), (94, true, 2), (95, true, 2), (96, true, 2), (97, true, 2), (98, true, 2), (99, true, 2), (100, true, 2), (101, true, 2), (102, true, 2), (103, true, 2), (104, true, 2), (105, true, 2), (106, true, 44), (107, false, 141), (108, false, 106), (109, false, 45)])
    (bcert := [(1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1260, false, 2), (1262, false, 2), (1268, false, 2), (1270, false, 2), (1284, false, 2), (1288, false, 2), (1316, false, 2), (1318, false, 2), (1324, false, 2), (1326, false, 2), (1332, false, 2), (1334, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
