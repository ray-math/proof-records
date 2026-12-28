import ProofLab.Erdos1011N41S9A5L5R63J37T3Sparse20

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t3_leaf40 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t3_sparse20)
    (cert := [(0, true, 12), (3, true, 12), (4, true, 12), (7, true, 12), (9, true, 12), (10, true, 24), (12, true, 1), (14, true, 1), (16, true, 1), (18, true, 12), (20, true, 12), (21, true, 12), (23, true, 12), (24, true, 12), (25, true, 12), (26, true, 12), (27, true, 144), (30, true, 1), (32, true, 1), (34, true, 1), (37, true, 36), (38, true, 1), (40, true, 1), (42, true, 1), (44, true, 36), (45, true, 11), (46, true, 11), (48, true, 12), (49, true, 3), (50, true, 12), (51, true, 12), (53, true, 12), (54, true, 11), (55, true, 11), (56, true, 10), (58, true, 5), (60, true, 11), (61, true, 10), (62, true, 12), (63, true, 4), (66, true, 36), (68, true, 36), (70, true, 1), (71, true, 17), (72, true, 12), (73, true, 12), (74, true, 12), (78, true, 12), (79, true, 36), (80, false, 144)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t3_sparse20_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t3_leaf41 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t3_sparse20)
    (cert := [(0, true, 18), (1, true, 4), (2, true, 18), (3, true, 18), (5, true, 18), (6, true, 2), (8, true, 18), (9, true, 18), (11, true, 16), (13, true, 16), (15, true, 16), (17, true, 2), (19, true, 16), (22, true, 62), (23, true, 18), (24, true, 18), (25, true, 38), (26, true, 18), (28, true, 18), (29, true, 20), (31, true, 16), (33, true, 16), (35, true, 16), (36, true, 18), (39, true, 16), (40, true, 10), (41, true, 6), (42, true, 16), (43, true, 18), (47, true, 34), (52, true, 18), (54, true, 2), (55, true, 8), (56, true, 18), (57, true, 6), (59, true, 14), (60, true, 2), (61, true, 2), (62, true, 18), (63, true, 12), (64, true, 14), (65, true, 18), (67, true, 18), (69, true, 7), (70, true, 2), (72, true, 18), (74, true, 14), (78, true, 18), (79, true, 74), (80, true, 18), (81, false, 20), (82, false, 62)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t3_sparse20_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
