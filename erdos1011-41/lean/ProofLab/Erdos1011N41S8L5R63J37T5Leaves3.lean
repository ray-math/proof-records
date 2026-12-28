import ProofLab.Erdos1011N41S8L5R63J37T5Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t5_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 5 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(205, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 5 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(205, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t5_sparse3)
    (cert := [(0, true, 2), (1, true, 3), (2, true, 5), (3, true, 5), (4, true, 5), (5, true, 5), (6, true, 5), (8, true, 5), (9, true, 5), (11, true, 5), (14, true, 15), (16, true, 8), (17, true, 25), (19, true, 5), (20, true, 5), (22, true, 5), (23, true, 5), (25, true, 7), (29, true, 15), (31, true, 10), (32, true, 15), (34, true, 7), (36, true, 15), (39, true, 10), (41, true, 15), (42, true, 5), (43, true, 5), (44, true, 7), (46, true, 3), (47, true, 4), (48, true, 1), (49, true, 16), (51, true, 2), (55, true, 2), (56, true, 2), (57, true, 3), (58, true, 5), (60, true, 5), (62, false, 7), (65, false, 15), (66, true, 8), (67, true, 5), (69, true, 5), (70, true, 15), (71, false, 10), (72, false, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t5_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t5_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 5 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(205, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 5 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(205, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t5_sparse3)
    (cert := [(0, true, 80), (2, true, 80), (4, true, 70), (5, true, 9), (7, true, 10), (8, true, 35), (9, true, 35), (10, true, 10), (11, true, 35), (12, true, 10), (13, true, 10), (14, true, 60), (15, true, 10), (16, true, 99), (18, true, 70), (19, true, 70), (20, true, 35), (21, true, 10), (22, true, 80), (23, true, 70), (24, true, 10), (25, true, 66), (26, true, 10), (27, true, 10), (28, true, 10), (29, true, 121), (30, true, 10), (31, true, 95), (33, true, 105), (34, true, 66), (35, true, 35), (36, true, 70), (37, true, 10), (38, true, 35), (40, true, 35), (41, true, 105), (42, true, 70), (44, true, 66), (45, true, 10), (46, true, 39), (47, true, 27), (48, true, 33), (49, true, 103), (50, true, 10), (51, true, 40), (52, true, 1), (53, true, 10), (54, true, 10), (55, true, 31), (56, true, 31), (57, true, 4), (58, true, 80), (59, true, 80), (60, true, 70), (61, true, 10), (62, false, 66), (63, false, 10), (64, false, 10), (65, false, 60), (66, true, 99), (67, true, 70), (68, true, 45), (69, true, 70), (70, true, 121), (71, false, 95), (72, true, 35)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t5_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
