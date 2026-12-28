import ProofLab.Erdos1011N41S8L5R127J37T3Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t3_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t3_sparse5)
    (cert := [(5, true, 2), (29, true, 7), (31, true, 1), (33, true, 1), (34, true, 3), (54, true, 2), (61, true, 1), (74, false, 7)])
    (bcert := [(137, false, 1), (230, false, 1), (233, false, 1), (236, false, 1), (244, false, 1), (292, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t3_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t3_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t3_sparse5)
    (cert := [(0, true, 308), (1, true, 382), (2, true, 154), (3, true, 368), (4, true, 214), (6, true, 74), (7, true, 14), (8, true, 74), (9, true, 14), (10, true, 368), (11, true, 368), (12, true, 308), (13, true, 74), (14, true, 14), (15, true, 74), (16, true, 14), (17, true, 30), (18, true, 58), (19, true, 14), (20, true, 14), (21, true, 294), (22, true, 182), (23, true, 368), (24, true, 182), (25, true, 88), (26, true, 70), (27, true, 382), (28, true, 70), (30, true, 74), (32, true, 14), (34, true, 294), (35, true, 88), (36, true, 14), (37, true, 14), (38, true, 182), (39, true, 74), (40, true, 70), (41, true, 74), (42, true, 14), (43, true, 56), (44, true, 88), (45, true, 42), (46, true, 28), (47, true, 70), (48, true, 70), (49, true, 74), (50, true, 14), (51, true, 74), (52, true, 72), (53, true, 110), (55, true, 14), (56, true, 6), (57, true, 82), (58, true, 14), (59, true, 14), (60, true, 35), (62, true, 112), (63, true, 308), (64, true, 382), (65, true, 294), (66, true, 14), (67, true, 74), (68, true, 294), (69, false, 14), (70, true, 308), (71, true, 368), (72, true, 736), (73, true, 200), (74, true, 74)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t3_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
