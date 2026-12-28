import ProofLab.Erdos1011N41S8L5R63J37T5Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t5_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 5 ++ [⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 5 ++ [⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t5_sparse8)
    (cert := [(0, true, 68), (1, true, 56), (2, true, 32), (3, true, 15), (4, true, 9), (5, true, 71), (6, true, 62), (7, true, 3), (8, true, 25), (9, true, 25), (10, true, 25), (11, true, 3), (12, true, 3), (13, true, 71), (14, true, 68), (15, true, 68), (18, true, 3), (19, true, 3), (20, true, 3), (21, true, 71), (22, true, 25), (23, true, 68), (24, true, 25), (25, true, 25), (26, true, 3), (27, true, 3), (29, true, 3), (30, true, 3), (31, true, 3), (32, true, 3), (33, true, 36), (34, true, 43), (35, true, 14), (38, true, 43), (39, true, 50), (40, true, 7), (42, true, 43), (43, true, 43), (44, true, 43), (45, true, 7), (46, true, 53), (48, true, 3), (52, true, 68), (53, true, 3), (54, true, 3), (55, true, 3), (56, true, 3), (58, true, 25), (60, true, 9), (61, true, 36), (62, true, 71), (63, true, 68), (64, true, 3), (65, true, 207), (66, false, 3), (67, true, 71), (68, true, 68)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t5_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t5_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 5 ++ [⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 5 ++ [⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t5_sparse8)
    (cert := [(0, true, 30), (1, true, 30), (4, true, 30), (5, true, 30), (8, true, 10), (9, true, 10), (10, true, 10), (13, true, 30), (14, true, 30), (15, true, 30), (16, true, 30), (17, true, 10), (22, true, 10), (24, true, 10), (25, true, 10), (28, true, 12), (33, true, 20), (35, true, 20), (36, true, 12), (37, true, 10), (38, true, 20), (39, true, 10), (41, true, 20), (43, true, 20), (44, true, 20), (47, true, 12), (49, true, 12), (50, true, 6), (51, true, 6), (52, true, 30), (57, true, 10), (59, true, 1), (60, true, 4), (61, true, 30), (62, true, 30), (63, true, 30), (65, true, 78), (66, true, 40), (67, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t5_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
