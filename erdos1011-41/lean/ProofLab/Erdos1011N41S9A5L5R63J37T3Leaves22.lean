import ProofLab.Erdos1011N41S9A5L5R63J37T3Sparse22

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t3_leaf44 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t3_sparse22)
    (cert := [(0, true, 11), (1, true, 11), (2, true, 11), (4, true, 11), (5, true, 11), (6, true, 11), (7, true, 11), (8, true, 11), (9, true, 11), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 11), (14, true, 11), (15, true, 11), (16, true, 11), (17, true, 11), (18, true, 11), (19, true, 11), (20, true, 11), (21, true, 10), (22, true, 99), (24, true, 1), (27, true, 1), (28, true, 1), (30, true, 22), (31, true, 1), (33, true, 1), (34, true, 1), (35, true, 22), (37, true, 9), (38, true, 10), (40, true, 4), (42, true, 22), (43, true, 10), (44, true, 10), (46, true, 3), (48, true, 11), (49, true, 2), (50, true, 10), (52, true, 22), (54, true, 11), (55, true, 11), (57, true, 1), (59, true, 10), (60, true, 11), (63, true, 76), (64, false, 99)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t3_sparse22_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t3_leaf45 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t3_sparse22)
    (cert := [(1, true, 72), (3, true, 78), (5, true, 78), (6, true, 78), (7, true, 78), (8, true, 78), (10, true, 42), (11, true, 42), (12, true, 42), (13, true, 26), (14, true, 26), (15, true, 78), (16, true, 78), (17, true, 78), (18, true, 78), (19, true, 78), (20, true, 78), (21, true, 36), (23, true, 78), (24, true, 36), (25, true, 6), (26, true, 24), (27, true, 18), (28, true, 42), (29, true, 52), (32, true, 42), (33, true, 42), (34, true, 42), (36, true, 52), (38, true, 78), (39, true, 36), (40, true, 6), (41, true, 52), (43, true, 6), (44, true, 36), (45, true, 78), (47, true, 6), (48, true, 78), (49, true, 6), (50, true, 36), (51, true, 6), (53, true, 52), (54, true, 26), (55, true, 26), (56, true, 3), (57, true, 13), (58, true, 23), (60, true, 78), (61, true, 6), (63, true, 504), (64, true, 78)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t3_sparse22_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
