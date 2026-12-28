import ProofLab.Erdos1011N41S9A5L5R63J37T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t2_sparse0)
    (cert := [(0, true, 7), (1, true, 7), (2, true, 7), (3, true, 64), (6, true, 57), (7, true, 7), (9, true, 7), (10, true, 64), (12, true, 35), (14, true, 26), (15, true, 16), (17, true, 22), (18, true, 20), (19, true, 7), (20, true, 7), (21, true, 28), (22, true, 7), (23, true, 7), (24, true, 7), (25, true, 7), (26, true, 7), (27, true, 7), (28, true, 225), (29, true, 28), (30, true, 260), (32, true, 42), (34, true, 42), (35, true, 42), (37, true, 42), (39, true, 38), (41, true, 4), (42, true, 42), (46, true, 42), (48, true, 42), (50, true, 22), (51, true, 22), (52, true, 40), (53, true, 42), (55, true, 64), (57, true, 20), (58, true, 57), (59, true, 84), (61, true, 7), (62, true, 35), (64, true, 42), (66, true, 35), (67, true, 7), (69, true, 21), (70, true, 7), (71, true, 7), (72, false, 225), (73, false, 99), (74, false, 28), (75, false, 260)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t2_sparse0)
    (cert := [(0, true, 8), (2, true, 8), (4, true, 8), (5, true, 8), (6, true, 15), (7, true, 8), (8, true, 8), (9, true, 8), (11, true, 8), (12, true, 16), (13, true, 15), (14, true, 6), (15, true, 3), (16, true, 15), (17, true, 9), (19, true, 8), (20, true, 4), (21, true, 12), (23, true, 8), (25, true, 8), (27, true, 8), (29, true, 24), (31, true, 337), (33, true, 24), (34, true, 24), (36, true, 24), (38, true, 24), (39, true, 9), (40, true, 15), (42, true, 6), (43, true, 15), (44, true, 3), (45, true, 4), (46, true, 8), (47, true, 12), (49, true, 24), (51, true, 48), (54, true, 24), (56, true, 48), (58, true, 7), (60, true, 48), (61, true, 8), (63, true, 16), (65, true, 24), (68, true, 24), (69, true, 12), (70, true, 8), (73, false, 31), (74, false, 24), (76, false, 337)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
