import ProofLab.Erdos1011N41S8L5R127J101T4Sparse9

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J101t4_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 4 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(174, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 4 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(174, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J101t4_sparse9)
    (cert := [(0, true, 8), (1, true, 5), (3, true, 11), (4, true, 17), (5, true, 16), (8, true, 1), (9, true, 3), (10, true, 18), (11, true, 19), (12, true, 1), (13, true, 3), (14, true, 1), (18, true, 1), (21, true, 2), (22, true, 2), (23, true, 3), (25, true, 18), (26, true, 16), (27, true, 1), (28, true, 16), (29, true, 14), (30, true, 1), (31, true, 1), (33, true, 16), (34, true, 17), (35, true, 1), (36, true, 18), (38, true, 1), (39, true, 2), (40, true, 18), (42, true, 1), (43, true, 2), (45, true, 1), (50, true, 16), (55, true, 1), (56, true, 2), (57, true, 3), (58, true, 2), (62, true, 8), (63, true, 20), (64, true, 17), (65, true, 19), (66, true, 16), (67, true, 17), (68, true, 16), (69, true, 1), (70, true, 1), (71, true, 2), (72, true, 1), (73, true, 2), (74, true, 1), (75, true, 1), (76, true, 2), (77, true, 3), (78, true, 2), (79, true, 1), (80, true, 1), (81, true, 1), (82, true, 1), (83, false, 3), (85, true, 18), (87, true, 2), (88, true, 1), (90, true, 18), (91, true, 18), (92, true, 37)])
    (bcert := [(1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1257, false, 1), (1260, false, 1), (1268, false, 1), (1284, false, 1), (1285, false, 1), (1288, false, 1), (1289, false, 1), (1316, false, 1), (1324, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J101t4_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J101t4_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 4 ++ [⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 4 ++ [⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J101t4_sparse9)
    (cert := [(2, true, 4), (4, true, 4), (6, true, 10), (7, true, 4), (15, true, 4), (16, true, 4), (17, true, 4), (19, true, 4), (20, true, 4), (24, true, 60), (29, true, 4), (30, true, 4), (31, true, 4), (32, true, 28), (35, true, 18), (37, true, 12), (41, true, 12), (44, true, 12), (46, true, 4), (47, true, 4), (48, true, 4), (49, true, 26), (51, true, 4), (52, true, 2), (53, true, 4), (54, true, 4), (55, true, 2), (57, true, 2), (59, true, 14), (60, true, 2), (61, true, 5), (63, true, 4), (66, true, 4), (68, true, 4), (83, true, 8), (84, false, 44), (85, false, 60)])
    (bcert := [(102, false, 2), (108, false, 2), (110, false, 4), (116, false, 2), (230, false, 16), (236, false, 16), (238, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J101t4_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
