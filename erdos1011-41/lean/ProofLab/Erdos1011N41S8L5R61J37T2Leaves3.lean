import ProofLab.Erdos1011N41S8L5R61J37T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 2 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 2 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t2_sparse3)
    (cert := [(0, true, 138), (1, true, 156), (2, true, 156), (3, true, 156), (4, true, 156), (5, true, 26), (6, true, 18), (8, true, 18), (11, true, 26), (12, true, 156), (13, true, 52), (14, true, 130), (16, true, 18), (17, true, 18), (18, true, 18), (19, true, 138), (20, true, 62), (26, true, 1054), (28, true, 156), (29, true, 18), (30, true, 746), (32, true, 182), (34, true, 26), (35, true, 156), (37, true, 18), (38, true, 18), (39, true, 18), (40, true, 200), (45, true, 18), (46, true, 18), (48, true, 200), (50, true, 182), (52, true, 364), (53, true, 26), (55, true, 156), (56, true, 104), (58, true, 130), (59, true, 130), (61, true, 18), (62, true, 200), (64, true, 156), (65, true, 44), (66, true, 76), (67, true, 102), (68, true, 22), (69, true, 382), (73, true, 18), (74, true, 18), (76, true, 18), (77, true, 18), (78, true, 9), (79, true, 82), (80, true, 156), (81, true, 156), (82, true, 156), (85, true, 156), (86, false, 746), (87, false, 1054)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 2 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 2 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t2_sparse3)
    (cert := [(0, true, 35), (2, true, 18), (3, true, 30), (4, true, 30), (5, true, 12), (7, true, 5), (9, true, 5), (10, true, 12), (12, true, 30), (14, true, 14), (15, true, 28), (19, true, 18), (21, true, 24), (22, true, 5), (23, true, 5), (24, true, 4), (25, true, 1), (27, true, 30), (28, true, 30), (30, true, 138), (31, true, 5), (32, true, 42), (33, true, 35), (34, true, 7), (36, true, 221), (41, true, 42), (42, true, 5), (43, true, 5), (44, true, 5), (47, true, 12), (49, true, 30), (50, true, 42), (51, true, 5), (52, true, 84), (53, true, 7), (54, true, 35), (57, true, 21), (58, true, 28), (60, true, 35), (63, true, 42), (64, true, 21), (65, true, 21), (68, true, 42), (70, true, 84), (71, true, 5), (72, true, 5), (75, true, 5), (79, true, 21), (80, true, 35), (81, true, 35), (82, true, 30), (83, true, 5), (85, true, 30), (86, false, 138), (87, true, 30), (88, false, 221)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
