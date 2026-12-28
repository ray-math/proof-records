import ProofLab.Erdos1011N41S8L5R127J37T2Sparse13

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_leaf26 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t2_sparse13)
    (cert := [(0, true, 4), (1, true, 2), (2, true, 4), (3, true, 2), (4, true, 2), (6, true, 2), (9, true, 4), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 8), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 16), (32, true, 2), (33, true, 2), (34, true, 2), (35, true, 2), (37, true, 2), (38, true, 2), (39, true, 2), (41, true, 2), (44, true, 2), (47, true, 2), (49, true, 2), (51, true, 2), (54, true, 2), (59, true, 2), (65, true, 2), (66, true, 2), (68, true, 2), (69, true, 1), (71, true, 4), (72, true, 4), (74, true, 2), (96, true, 6), (97, false, 8), (98, true, 2), (99, true, 4), (102, true, 2), (103, false, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t2_sparse13_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_leaf27 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t2_sparse13)
    (cert := [(0, true, 352), (2, true, 308), (3, true, 220), (4, true, 198), (5, true, 66), (6, true, 110), (7, true, 22), (8, true, 88), (9, true, 220), (10, true, 286), (11, true, 264), (12, true, 286), (13, true, 66), (14, true, 1736), (15, true, 154), (16, true, 22), (17, true, 22), (18, true, 88), (19, true, 88), (20, true, 154), (21, true, 88), (22, true, 176), (23, true, 88), (24, true, 198), (25, true, 316), (26, true, 220), (27, true, 286), (28, true, 18), (30, true, 286), (31, true, 18), (34, true, 198), (36, true, 22), (39, true, 108), (40, true, 88), (41, true, 18), (42, true, 66), (43, true, 88), (45, true, 18), (46, true, 88), (48, true, 18), (50, true, 18), (52, true, 18), (53, true, 66), (55, true, 88), (56, true, 88), (57, true, 88), (58, true, 88), (60, true, 196), (61, true, 88), (62, true, 22), (63, true, 66), (64, true, 88), (65, true, 88), (67, true, 88), (68, true, 88), (69, true, 9), (70, true, 90), (71, true, 374), (72, true, 352), (73, true, 198), (75, true, 88), (76, true, 22), (77, true, 88), (78, true, 66), (79, true, 88), (80, true, 88), (81, true, 66), (82, true, 88), (83, true, 88), (84, true, 88), (85, true, 88), (86, true, 88), (87, true, 88), (88, true, 88), (89, true, 88), (90, true, 88), (91, true, 88), (92, true, 88), (93, true, 88), (94, true, 66), (95, true, 22), (96, true, 506), (97, false, 1736), (98, true, 198), (99, true, 550), (100, true, 178), (101, true, 208), (102, true, 220), (103, true, 178)])
    (bcert := [(1252, false, 88), (1253, false, 88), (1254, false, 88), (1256, false, 88), (1257, false, 88), (1260, false, 88), (1262, false, 88), (1268, false, 88), (1270, false, 88), (1284, false, 88), (1285, false, 88), (1286, false, 66), (1288, false, 88), (1289, false, 88), (1316, false, 88), (1318, false, 88), (1324, false, 88), (1326, false, 88), (1332, false, 88), (1334, false, 88)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t2_sparse13_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
