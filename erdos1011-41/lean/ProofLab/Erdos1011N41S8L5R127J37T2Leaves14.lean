import ProofLab.Erdos1011N41S8L5R127J37T2Sparse14

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_leaf28 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t2_sparse14)
    (cert := [(0, true, 56), (1, true, 56), (2, true, 16), (3, true, 42), (4, true, 42), (5, true, 48), (7, true, 56), (8, true, 28), (9, true, 14), (11, true, 56), (12, true, 56), (14, true, 14), (15, true, 42), (16, true, 42), (18, true, 14), (19, true, 14), (21, true, 14), (22, true, 516), (23, true, 48), (25, true, 84), (27, true, 48), (28, true, 6), (29, true, 90), (31, true, 6), (33, true, 14), (34, true, 84), (35, true, 42), (36, true, 42), (37, true, 174), (39, true, 42), (41, true, 14), (43, true, 14), (45, true, 56), (46, true, 48), (47, true, 6), (48, true, 42), (50, true, 2), (51, true, 4), (52, true, 2), (53, true, 4), (54, true, 6), (55, true, 6), (57, true, 14), (58, true, 42), (59, true, 42), (61, true, 132), (64, true, 14), (65, true, 2), (66, true, 12), (69, true, 14), (70, true, 3), (71, true, 42), (72, true, 12), (73, true, 42), (74, true, 14), (75, true, 112), (76, true, 42), (77, false, 516), (78, false, 138)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t2_sparse14_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_leaf29 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t2_sparse14)
    (cert := [(1, true, 2), (3, true, 1), (4, true, 1), (5, true, 3), (6, true, 2), (7, true, 2), (10, true, 1), (11, true, 2), (12, true, 2), (13, true, 6), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 1), (18, true, 1), (20, true, 1), (21, true, 1), (22, true, 6), (23, true, 2), (24, true, 30), (26, true, 4), (27, true, 2), (30, true, 1), (32, true, 1), (34, true, 4), (35, true, 4), (38, true, 8), (39, true, 1), (40, true, 1), (42, true, 1), (43, true, 1), (44, true, 3), (46, true, 2), (49, true, 2), (56, true, 1), (58, true, 2), (60, true, 2), (62, true, 6), (63, true, 1), (67, true, 1), (68, true, 1), (71, true, 2), (72, true, 2), (73, true, 1), (74, true, 1), (75, true, 4), (76, true, 1), (77, false, 6), (80, false, 6), (81, false, 30)])
    (bcert := [(244, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t2_sparse14_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
