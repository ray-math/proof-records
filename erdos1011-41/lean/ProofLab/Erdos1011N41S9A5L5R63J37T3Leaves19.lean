import ProofLab.Erdos1011N41S9A5L5R63J37T3Sparse19

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t3_leaf38 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(390, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(421, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(390, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(421, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t3_sparse19)
    (cert := [(0, true, 12), (1, true, 12), (3, true, 72), (5, true, 72), (6, true, 84), (7, true, 84), (10, true, 48), (11, true, 36), (12, true, 12), (13, true, 48), (14, true, 70), (16, true, 84), (17, true, 84), (18, true, 84), (19, true, 84), (22, true, 84), (23, true, 84), (24, true, 84), (25, true, 48), (26, true, 48), (28, true, 12), (29, true, 36), (32, true, 14), (33, true, 56), (35, true, 48), (37, true, 24), (38, true, 24), (40, true, 48), (41, true, 14), (42, true, 14), (43, true, 42), (44, true, 36), (45, true, 84), (48, true, 12), (49, true, 70), (51, true, 72), (52, true, 60), (55, true, 12), (56, true, 24), (57, true, 84), (59, true, 24), (60, true, 12), (61, true, 70), (62, true, 28), (63, true, 42), (65, true, 6), (66, true, 35), (67, true, 1), (68, true, 84), (69, true, 84), (70, true, 84), (74, true, 84), (77, true, 252), (79, true, 252)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t3_sparse19_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t3_leaf39 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(390, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(390, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t3_sparse19)
    (cert := [(2, true, 12), (3, true, 14), (4, true, 14), (6, true, 14), (7, true, 14), (8, true, 2), (9, true, 6), (11, true, 8), (13, true, 8), (14, true, 14), (15, true, 14), (16, true, 14), (17, true, 14), (18, true, 14), (20, true, 14), (21, true, 14), (25, true, 8), (27, true, 8), (28, true, 4), (30, true, 4), (31, true, 14), (34, true, 8), (36, true, 8), (39, true, 8), (43, true, 14), (44, true, 2), (46, true, 4), (47, true, 2), (48, true, 14), (49, true, 14), (50, true, 6), (51, true, 6), (53, true, 10), (54, true, 2), (56, true, 2), (57, true, 6), (58, true, 14), (60, true, 2), (61, true, 14), (62, true, 14), (64, true, 1), (66, true, 6), (68, true, 14), (69, true, 14), (70, true, 2), (73, true, 14), (74, true, 14), (77, true, 28), (78, true, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t3_sparse19_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
