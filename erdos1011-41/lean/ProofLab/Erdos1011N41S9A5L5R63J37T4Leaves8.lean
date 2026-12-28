import ProofLab.Erdos1011N41S9A5L5R63J37T4Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t4_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 4 ++ [⟨[(421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 4 ++ [⟨[(421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t4_sparse8)
    (cert := [(0, true, 84), (1, true, 84), (2, true, 60), (3, true, 84), (6, true, 84), (7, true, 84), (8, true, 30), (9, true, 24), (11, true, 54), (12, true, 6), (13, true, 48), (14, true, 28), (15, true, 28), (16, true, 14), (24, true, 84), (25, true, 84), (26, true, 84), (27, true, 84), (28, true, 84), (29, true, 54), (31, true, 54), (32, true, 54), (34, true, 56), (36, true, 14), (37, true, 54), (39, true, 24), (40, true, 30), (41, true, 54), (43, true, 56), (44, true, 14), (46, true, 30), (48, true, 84), (49, true, 12), (50, true, 12), (51, true, 70), (53, true, 84), (54, true, 6), (55, true, 48), (56, true, 24), (57, true, 30), (58, true, 24), (59, true, 84), (62, true, 24), (64, true, 70), (65, true, 70), (67, true, 5), (68, true, 7), (69, true, 30), (71, true, 84), (72, true, 24), (73, true, 252), (75, true, 84), (76, true, 84)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t4_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t4_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 4 ++ [⟨[(421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 4 ++ [⟨[(421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t4_sparse8)
    (cert := [(2, true, 4), (3, true, 4), (4, true, 4), (5, true, 4), (6, true, 4), (7, true, 4), (8, true, 2), (10, true, 2), (12, true, 2), (14, true, 2), (17, true, 4), (18, true, 4), (19, true, 4), (20, true, 2), (21, true, 4), (22, true, 4), (23, true, 4), (26, true, 4), (27, true, 4), (28, true, 2), (30, true, 2), (31, true, 2), (33, true, 2), (35, true, 2), (38, true, 2), (40, true, 2), (42, true, 2), (45, true, 2), (46, true, 4), (47, true, 2), (52, true, 2), (53, true, 2), (54, true, 4), (60, true, 2), (61, true, 4), (63, true, 2), (66, true, 2), (69, true, 1), (70, true, 1), (71, true, 4), (73, true, 10), (74, true, 26)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t4_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
