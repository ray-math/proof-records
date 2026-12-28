import ProofLab.Erdos1011N41S9A5L5R63J37T3Sparse18

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t3_leaf36 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(390, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(390, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t3_sparse18)
    (cert := [(0, true, 18), (1, true, 18), (2, true, 18), (3, true, 4), (4, true, 14), (5, true, 18), (6, true, 2), (7, true, 18), (8, true, 16), (10, true, 16), (11, true, 16), (12, true, 18), (13, true, 38), (14, true, 18), (15, true, 62), (17, true, 18), (18, true, 18), (19, true, 18), (20, true, 20), (21, true, 2), (22, true, 14), (23, true, 16), (25, true, 16), (26, true, 18), (27, true, 16), (29, true, 16), (31, true, 16), (32, true, 18), (33, true, 2), (34, true, 18), (35, true, 14), (36, true, 18), (39, true, 34), (42, true, 14), (43, true, 2), (44, true, 18), (45, true, 2), (46, true, 10), (47, true, 2), (48, true, 14), (49, true, 2), (50, true, 16), (51, true, 16), (52, true, 2), (53, true, 7), (54, true, 2), (55, true, 18), (56, true, 18), (59, true, 38), (60, true, 18), (63, true, 54), (65, false, 20), (66, false, 62)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t3_sparse18_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t3_leaf37 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(390, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(390, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t3_sparse18)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 12), (4, true, 2), (7, true, 14), (8, true, 8), (9, true, 2), (10, true, 6), (11, true, 8), (12, true, 14), (13, true, 14), (14, true, 14), (16, true, 14), (17, true, 14), (18, true, 14), (19, true, 14), (21, true, 6), (22, true, 2), (24, true, 8), (25, true, 8), (26, true, 14), (27, true, 8), (28, true, 8), (30, true, 4), (31, true, 4), (32, true, 14), (33, true, 4), (34, true, 14), (35, true, 4), (37, true, 14), (38, true, 12), (40, true, 10), (41, true, 2), (43, true, 6), (44, true, 10), (45, true, 6), (48, true, 2), (50, true, 14), (51, true, 14), (53, true, 1), (54, true, 6), (55, true, 14), (56, true, 14), (59, true, 14), (60, true, 14), (63, true, 42), (66, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t3_sparse18_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
