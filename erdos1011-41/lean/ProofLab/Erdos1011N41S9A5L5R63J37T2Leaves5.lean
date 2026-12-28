import ProofLab.Erdos1011N41S9A5L5R63J37T2Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t2_sparse5)
    (cert := [(0, true, 8), (3, true, 8), (4, true, 8), (5, true, 21), (7, true, 8), (9, true, 8), (11, true, 8), (12, true, 8), (13, true, 24), (17, true, 21), (18, true, 10), (19, true, 1), (21, true, 21), (22, true, 10), (23, true, 1), (24, true, 8), (25, true, 5), (26, true, 19), (30, true, 8), (31, true, 8), (32, true, 8), (33, true, 8), (34, true, 32), (35, true, 8), (39, true, 435), (42, true, 32), (46, true, 32), (48, true, 32), (52, true, 32), (53, true, 11), (54, true, 21), (56, true, 11), (57, true, 21), (59, true, 3), (60, true, 8), (61, true, 21), (65, true, 32), (68, true, 64), (72, true, 32), (75, true, 64), (76, true, 13), (79, true, 64), (80, true, 8), (81, true, 24), (85, true, 32), (87, true, 32), (88, true, 16), (91, true, 8), (93, false, 32), (94, false, 45), (95, true, 8), (98, false, 435)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t2_sparse5)
    (cert := [(1, true, 20), (2, true, 20), (5, true, 20), (6, true, 20), (7, true, 20), (8, true, 17), (10, true, 17), (11, true, 20), (13, true, 10), (14, true, 30), (15, true, 20), (16, true, 10), (18, true, 1), (19, true, 2), (20, true, 30), (22, true, 3), (25, true, 1), (26, true, 2), (27, true, 20), (28, true, 10), (29, true, 30), (31, true, 60), (34, true, 420), (35, true, 304), (36, true, 20), (37, true, 20), (38, true, 30), (40, true, 304), (41, true, 3), (43, true, 284), (44, true, 30), (45, true, 3), (47, true, 3), (49, true, 30), (50, true, 30), (51, true, 60), (53, true, 3), (55, true, 30), (58, true, 3), (59, true, 3), (62, true, 30), (63, true, 10), (64, true, 20), (65, true, 60), (66, true, 30), (67, true, 16), (69, true, 17), (70, true, 30), (71, true, 60), (73, true, 17), (74, true, 16), (77, true, 17), (78, true, 16), (82, true, 10), (83, true, 20), (84, true, 60), (86, true, 60), (89, true, 3), (90, true, 12), (91, true, 20), (92, true, 20), (93, false, 420), (95, true, 304), (96, true, 20), (97, true, 20), (98, true, 304), (99, false, 284)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
