import ProofLab.Erdos1011N41S8L5R63J37T4Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t4_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t4_sparse5)
    (cert := [(0, true, 6), (3, true, 10), (4, true, 10), (5, true, 6), (6, true, 10), (7, true, 10), (9, true, 4), (13, true, 4), (16, true, 6), (17, true, 10), (21, true, 2), (22, true, 2), (23, true, 4), (24, true, 10), (25, true, 10), (27, true, 18), (29, true, 56), (30, true, 4), (34, true, 4), (35, true, 10), (36, true, 4), (40, true, 6), (41, true, 6), (43, true, 10), (44, true, 6), (46, true, 4), (49, true, 6), (53, true, 4), (54, true, 6), (55, true, 6), (57, true, 16), (59, true, 4), (64, true, 3), (65, true, 6), (66, true, 10), (67, true, 6), (69, true, 4), (70, true, 6), (71, false, 4), (72, false, 18), (74, false, 56), (75, true, 10), (77, true, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t4_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t4_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t4_sparse5)
    (cert := [(0, true, 8), (1, true, 20), (2, true, 27), (3, true, 35), (5, true, 20), (6, true, 30), (8, true, 10), (10, true, 5), (11, true, 3), (12, true, 3), (14, true, 3), (15, true, 5), (16, true, 35), (17, true, 35), (18, true, 30), (19, true, 26), (20, true, 35), (26, true, 5), (27, true, 80), (28, true, 3), (29, true, 83), (31, true, 3), (32, true, 3), (33, true, 5), (35, true, 30), (37, true, 5), (38, true, 5), (39, true, 5), (40, true, 30), (41, true, 21), (42, true, 12), (43, true, 30), (44, true, 1), (45, true, 32), (47, true, 6), (48, true, 21), (49, true, 17), (50, true, 5), (51, true, 6), (52, true, 5), (53, true, 30), (55, true, 30), (56, true, 60), (58, true, 3), (60, true, 5), (61, true, 5), (62, true, 8), (63, true, 3), (64, true, 12), (65, true, 35), (66, true, 35), (67, true, 30), (68, true, 5), (70, true, 30), (72, false, 80), (74, false, 83), (75, true, 40), (76, true, 91)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t4_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
