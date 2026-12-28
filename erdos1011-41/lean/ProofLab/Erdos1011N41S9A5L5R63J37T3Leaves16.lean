import ProofLab.Erdos1011N41S9A5L5R63J37T3Sparse16

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t3_leaf32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t3_sparse16)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (8, true, 2), (10, true, 2), (13, true, 1), (14, true, 1), (16, true, 1), (18, true, 2), (19, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (31, true, 1), (33, true, 1), (35, true, 1), (37, true, 2), (38, true, 1), (39, true, 1), (42, true, 1), (44, true, 2), (45, true, 2), (47, true, 1), (49, true, 2), (51, true, 1), (54, true, 1), (55, true, 1), (57, true, 2), (59, true, 1), (60, true, 2), (63, true, 2), (64, true, 1), (67, true, 2), (68, true, 2), (71, true, 2), (72, true, 2), (74, true, 2), (79, true, 2), (81, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t3_sparse16_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t3_leaf33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t3_sparse16)
    (cert := [(3, true, 4), (4, true, 4), (5, true, 4), (6, true, 4), (7, true, 2), (9, true, 2), (10, true, 4), (11, true, 4), (12, true, 1), (15, true, 1), (16, true, 1), (17, true, 8), (20, true, 4), (21, true, 36), (26, true, 4), (27, true, 4), (28, true, 4), (29, true, 36), (30, true, 1), (32, true, 32), (34, true, 1), (35, true, 1), (36, true, 8), (38, true, 1), (40, true, 1), (41, true, 1), (43, true, 4), (44, true, 4), (46, true, 3), (47, true, 2), (48, true, 4), (50, true, 8), (51, true, 2), (52, true, 4), (53, true, 2), (54, true, 1), (56, true, 2), (57, true, 4), (58, true, 3), (61, true, 4), (62, true, 4), (63, true, 8), (64, true, 1), (65, true, 3), (66, true, 4), (68, true, 4), (72, true, 36), (74, true, 4), (76, true, 4), (78, true, 44), (79, false, 32)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t3_sparse16_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
