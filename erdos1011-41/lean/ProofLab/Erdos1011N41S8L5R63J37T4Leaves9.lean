import ProofLab.Erdos1011N41S8L5R63J37T4Sparse9

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t4_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t4_sparse9)
    (cert := [(0, true, 98), (1, true, 106), (3, true, 82), (4, true, 110), (5, true, 4), (6, true, 44), (7, true, 104), (8, true, 24), (9, true, 54), (10, true, 2), (11, true, 2), (12, true, 12), (15, true, 12), (17, true, 2), (21, true, 2), (22, true, 2), (23, true, 10), (24, true, 110), (27, true, 2), (28, true, 4), (29, true, 2), (31, true, 10), (32, true, 12), (35, true, 10), (36, true, 774), (39, true, 108), (42, true, 14), (44, true, 110), (46, true, 12), (49, true, 98), (50, true, 12), (51, true, 14), (52, true, 12), (54, true, 12), (57, true, 776), (58, true, 678), (61, true, 2), (62, true, 96), (65, true, 110), (67, true, 2), (68, true, 96), (69, true, 14), (73, true, 98), (77, true, 10), (78, true, 110), (81, true, 12), (82, true, 62), (84, true, 46), (85, true, 208), (87, true, 12), (89, true, 14), (90, true, 12), (92, true, 10), (93, true, 12), (95, true, 10), (98, true, 49), (99, true, 108), (100, true, 100), (101, true, 96), (103, true, 2), (105, true, 10), (106, true, 2), (107, true, 776), (108, false, 690), (109, true, 774), (110, true, 110), (111, true, 108)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t4_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t4_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t4_sparse9)
    (cert := [(0, true, 32), (2, true, 3), (7, true, 56), (9, true, 34), (10, true, 28), (13, true, 23), (14, true, 2), (16, true, 31), (18, true, 31), (19, true, 22), (20, true, 1), (25, true, 34), (26, true, 28), (30, true, 1), (32, true, 12), (33, true, 11), (34, true, 1), (37, true, 31), (38, true, 508), (40, true, 22), (41, true, 31), (43, true, 280), (45, true, 1), (47, true, 22), (48, true, 84), (53, true, 23), (55, true, 23), (56, true, 23), (59, true, 56), (60, true, 34), (61, true, 32), (62, true, 26), (63, true, 35), (64, true, 22), (66, true, 84), (68, true, 26), (70, true, 57), (71, true, 1), (72, true, 4), (74, true, 115), (75, true, 84), (76, true, 23), (79, true, 28), (80, true, 34), (83, true, 84), (86, true, 146), (88, true, 31), (91, true, 23), (94, true, 23), (96, true, 54), (97, true, 31), (99, true, 57), (100, true, 35), (101, true, 34), (102, true, 1), (104, true, 22), (108, true, 90), (109, false, 508), (110, false, 311)])
    (bcert := [(166, false, 29), (300, false, 67)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t4_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
