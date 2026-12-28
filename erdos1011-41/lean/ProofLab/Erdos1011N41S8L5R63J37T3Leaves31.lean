import ProofLab.Erdos1011N41S8L5R63J37T3Sparse31

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf62 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse31)
    (cert := [(0, true, 22), (3, true, 20), (4, true, 28), (5, true, 28), (6, true, 8), (8, true, 14), (10, true, 8), (11, true, 14), (12, true, 8), (13, true, 14), (14, true, 50), (18, true, 8), (19, true, 8), (20, true, 28), (21, true, 78), (22, true, 262), (23, true, 28), (24, true, 14), (25, true, 8), (26, true, 36), (28, true, 36), (29, true, 14), (30, true, 14), (31, true, 42), (32, true, 8), (33, true, 8), (34, true, 4), (35, true, 4), (36, true, 36), (37, true, 36), (38, true, 36), (39, true, 14), (40, true, 42), (41, true, 20), (42, true, 8), (43, true, 8), (44, true, 36), (46, true, 14), (47, true, 42), (48, true, 42), (49, true, 70), (50, true, 8), (52, true, 22), (53, true, 8), (54, true, 14), (56, true, 7), (57, true, 7), (58, true, 36), (59, true, 86), (60, true, 28), (61, true, 8), (62, true, 36), (63, false, 14), (64, false, 262), (65, true, 72), (66, false, 64), (67, false, 42), (68, true, 28), (69, true, 8), (70, false, 8), (71, true, 44), (72, true, 106)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse31_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf63 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse31)
    (cert := [(0, true, 4), (1, true, 2), (2, true, 4), (4, true, 2), (5, true, 4), (7, true, 2), (9, true, 2), (11, true, 2), (13, true, 2), (14, true, 4), (15, true, 2), (16, true, 4), (17, true, 8), (22, true, 28), (23, true, 4), (24, true, 2), (26, true, 4), (27, true, 4), (29, true, 2), (30, true, 2), (31, true, 6), (36, true, 4), (37, true, 4), (39, true, 2), (40, true, 6), (42, true, 4), (44, true, 4), (45, true, 4), (46, true, 2), (47, true, 6), (48, true, 6), (49, true, 10), (51, true, 2), (55, true, 2), (56, true, 1), (57, true, 1), (59, true, 6), (60, true, 4), (62, true, 4), (63, false, 2), (64, false, 28), (65, true, 8), (66, false, 6), (67, false, 6), (68, true, 4), (69, true, 4), (70, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse31_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
