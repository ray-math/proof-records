import ProofLab.Erdos1011N41S8L5R127J101T4Sparse12

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J101t4_leaf24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 4 ++ [⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 4 ++ [⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J101t4_sparse12)
    (cert := [(0, true, 6), (1, true, 1), (2, true, 7), (3, true, 1), (4, true, 4), (7, true, 1), (8, true, 1), (9, true, 6), (10, true, 5), (11, true, 2), (12, true, 1), (13, true, 6), (15, true, 6), (16, true, 7), (17, true, 6), (18, true, 1), (19, true, 6), (21, true, 7), (22, true, 6), (25, true, 1), (26, true, 6), (27, true, 1), (28, true, 1), (29, true, 1), (30, true, 1), (31, true, 30), (32, true, 1), (33, true, 6), (34, true, 1), (35, true, 1), (36, true, 1), (37, true, 1), (38, true, 6), (39, true, 1), (40, true, 6), (42, true, 12), (43, true, 1), (44, true, 5), (45, true, 2), (46, true, 1), (49, true, 1), (50, true, 6), (52, true, 3), (53, true, 7), (54, true, 7), (55, true, 6), (56, true, 6), (57, true, 1), (58, true, 6), (59, true, 1), (60, true, 7), (61, true, 1), (62, true, 6), (63, true, 7), (65, false, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J101t4_sparse12_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J101t4_leaf25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 4 ++ [⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 4 ++ [⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J101t4_sparse12)
    (cert := [(0, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (14, true, 10), (16, true, 2), (17, true, 2), (20, true, 6), (21, true, 2), (23, true, 6), (24, true, 2), (41, true, 2), (44, true, 2), (47, true, 2), (48, true, 2), (50, true, 2), (51, true, 1), (53, true, 2), (54, true, 2), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 2), (63, true, 2), (64, true, 2), (66, false, 14)])
    (bcert := [(102, false, 2), (108, false, 2), (110, false, 2), (116, false, 2), (118, false, 2), (236, false, 2), (244, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J101t4_sparse12_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
