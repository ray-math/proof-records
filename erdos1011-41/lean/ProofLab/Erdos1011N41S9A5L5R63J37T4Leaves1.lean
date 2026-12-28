import ProofLab.Erdos1011N41S9A5L5R63J37T4Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t4_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 4 ++ [⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(425, (1 : Int))], some (1 : Int), none⟩, ⟨[(440, (1 : Int))], some (1 : Int), none⟩, ⟨[(452, (1 : Int))], some (1 : Int), none⟩, ⟨[(453, (1 : Int))], some (1 : Int), none⟩, ⟨[(456, (1 : Int))], some (1 : Int), none⟩, ⟨[(457, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 4 ++ [⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(425, (1 : Int))], some (1 : Int), none⟩, ⟨[(440, (1 : Int))], some (1 : Int), none⟩, ⟨[(452, (1 : Int))], some (1 : Int), none⟩, ⟨[(453, (1 : Int))], some (1 : Int), none⟩, ⟨[(456, (1 : Int))], some (1 : Int), none⟩, ⟨[(457, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t4_sparse1)
    (cert := [(2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (8, true, 12), (9, true, 36), (10, true, 12), (11, true, 1), (12, true, 12), (13, true, 1), (14, true, 12), (15, true, 1), (16, true, 48), (24, true, 132), (25, true, 48), (26, true, 120), (28, true, 13), (29, true, 36), (31, true, 13), (33, true, 13), (34, true, 1), (35, true, 12), (37, true, 12), (38, true, 1), (39, true, 12), (40, true, 1), (41, true, 12), (42, true, 12), (43, true, 12), (44, true, 12), (46, true, 10), (48, true, 51), (49, true, 48), (51, true, 11), (53, true, 50), (55, true, 12), (56, true, 11), (57, true, 28), (58, true, 10), (60, true, 36), (62, true, 12), (63, true, 48), (66, true, 13), (67, true, 11), (68, true, 12), (69, true, 12), (70, false, 120), (71, false, 36), (77, false, 48), (79, true, 132), (80, true, 48)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t4_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 4 ++ [⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(425, (1 : Int))], some (1 : Int), none⟩, ⟨[(440, (1 : Int))], some (1 : Int), none⟩, ⟨[(452, (1 : Int))], some (1 : Int), none⟩, ⟨[(453, (1 : Int))], some (1 : Int), none⟩, ⟨[(456, (1 : Int))], some (1 : Int), none⟩, ⟨[(457, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 4 ++ [⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(425, (1 : Int))], some (1 : Int), none⟩, ⟨[(440, (1 : Int))], some (1 : Int), none⟩, ⟨[(452, (1 : Int))], some (1 : Int), none⟩, ⟨[(453, (1 : Int))], some (1 : Int), none⟩, ⟨[(456, (1 : Int))], some (1 : Int), none⟩, ⟨[(457, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t4_sparse1)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 24), (5, true, 26), (6, true, 24), (7, true, 26), (8, true, 26), (11, true, 14), (12, true, 12), (13, true, 2), (15, true, 14), (16, true, 26), (17, true, 26), (18, true, 26), (19, true, 26), (20, true, 26), (21, true, 26), (22, true, 26), (23, true, 12), (27, true, 14), (30, true, 14), (32, true, 14), (34, true, 10), (36, true, 4), (37, true, 14), (39, true, 12), (40, true, 2), (44, true, 26), (45, true, 26), (46, true, 2), (47, true, 12), (50, true, 26), (51, true, 22), (52, true, 12), (53, true, 6), (54, true, 2), (57, true, 20), (58, true, 20), (59, true, 2), (61, true, 26), (64, true, 26), (65, true, 1), (66, true, 12), (68, true, 26), (69, true, 26), (77, false, 26), (78, true, 168)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
