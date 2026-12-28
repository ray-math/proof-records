import ProofLab.Erdos1011N41S9A5L5R63J37T5Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t5_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 5 ++ [⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 5 ++ [⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t5_sparse1)
    (cert := [(1, true, 12), (3, true, 12), (5, true, 12), (7, true, 12), (8, true, 12), (9, true, 12), (10, true, 4), (11, true, 8), (13, true, 4), (15, true, 4), (16, true, 8), (17, true, 2), (18, true, 12), (26, true, 12), (27, true, 12), (28, true, 4), (30, true, 4), (31, true, 4), (32, true, 4), (33, true, 4), (35, true, 4), (36, true, 12), (38, true, 2), (40, true, 8), (41, true, 8), (44, true, 8), (46, true, 8), (47, true, 6), (49, true, 12), (50, true, 12), (53, true, 2), (55, true, 12), (57, true, 4), (58, true, 4), (59, true, 12), (60, true, 4), (61, true, 4), (62, true, 12), (63, true, 8), (67, true, 12), (68, true, 2), (69, true, 12), (71, true, 2), (72, true, 7), (73, true, 1), (74, true, 12), (77, true, 12), (78, true, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t5_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t5_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 5 ++ [⟨[(344, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 5 ++ [⟨[(344, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t5_sparse1)
    (cert := [(0, true, 204), (2, true, 204), (4, true, 204), (5, true, 204), (6, true, 204), (9, true, 204), (10, true, 12), (12, true, 108), (13, true, 96), (14, true, 12), (16, true, 108), (17, true, 170), (19, true, 204), (20, true, 204), (21, true, 96), (22, true, 204), (23, true, 204), (24, true, 204), (25, true, 204), (28, true, 12), (29, true, 96), (31, true, 108), (34, true, 96), (35, true, 12), (37, true, 170), (39, true, 108), (42, true, 72), (43, true, 36), (45, true, 108), (47, true, 170), (48, true, 192), (49, true, 96), (51, true, 36), (52, true, 68), (53, true, 34), (54, true, 34), (56, true, 34), (58, true, 192), (59, true, 132), (64, true, 192), (65, true, 132), (66, true, 136), (68, true, 34), (70, true, 170), (72, true, 85), (73, true, 23), (75, true, 204), (76, true, 1320)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t5_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
