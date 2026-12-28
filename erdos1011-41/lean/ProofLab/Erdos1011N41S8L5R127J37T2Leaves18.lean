import ProofLab.Erdos1011N41S8L5R127J37T2Sparse18

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_leaf36 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t2_sparse18)
    (cert := [(0, true, 48), (2, true, 242), (5, true, 27), (6, true, 114), (7, true, 194), (8, true, 167), (9, true, 76), (10, true, 170), (11, true, 24), (12, true, 19), (13, true, 29), (14, true, 24), (15, true, 242), (16, true, 315), (17, true, 48), (18, true, 243), (19, true, 24), (20, true, 18), (21, true, 110), (22, true, 73), (23, true, 24), (24, true, 48), (25, true, 48), (26, true, 36), (27, true, 12), (30, true, 104), (31, true, 170), (32, true, 170), (33, true, 104), (35, true, 38), (36, true, 194), (37, true, 38), (39, true, 1536), (41, true, 170), (42, true, 170), (44, true, 340), (45, true, 60), (46, true, 68), (47, true, 24), (48, true, 104), (49, true, 104), (51, true, 38), (52, true, 128), (54, true, 38), (56, true, 38), (57, true, 38), (58, true, 38), (59, true, 24), (60, true, 128), (61, true, 104), (63, true, 298), (64, true, 62), (65, true, 24), (66, true, 24), (67, true, 62), (68, true, 19), (70, true, 66), (71, true, 218), (72, true, 242), (73, true, 170), (74, true, 24), (75, true, 24), (76, true, 24), (77, true, 24), (78, true, 24), (79, true, 24), (80, true, 24), (81, true, 24), (82, true, 24), (83, true, 24), (84, true, 24), (85, true, 24), (86, true, 24), (87, true, 24), (88, true, 557), (89, true, 243), (91, true, 170), (93, false, 73), (94, true, 90), (95, false, 1536)])
    (bcert := [(1252, false, 24), (1253, false, 24), (1254, false, 24), (1256, false, 24), (1260, false, 24), (1262, false, 24), (1268, false, 24), (1270, false, 24), (1284, false, 24), (1288, false, 24), (1316, false, 24), (1318, false, 24), (1324, false, 24), (1326, false, 24), (1332, false, 24), (1334, false, 24)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t2_sparse18_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_leaf37 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t2_sparse18)
    (cert := [(1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (7, true, 2), (8, true, 2), (18, true, 2), (28, true, 2), (29, true, 6), (33, true, 2), (34, true, 2), (36, true, 2), (38, true, 2), (40, true, 2), (43, true, 2), (49, true, 2), (50, true, 2), (53, true, 2), (55, true, 2), (57, true, 2), (58, true, 2), (62, true, 2), (69, true, 1), (71, true, 2), (73, true, 2), (89, true, 2), (90, true, 2), (95, true, 2), (96, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t2_sparse18_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
