import ProofLab.Erdos1011N41S9A5L5R63J37T2Sparse13

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t2_leaf26 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(457, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(457, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t2_sparse13)
    (cert := [(1, true, 5), (2, true, 5), (3, true, 5), (5, true, 5), (6, true, 5), (8, true, 5), (9, true, 5), (10, true, 10), (11, true, 5), (12, true, 5), (14, true, 5), (15, true, 5), (16, true, 1), (17, true, 5), (18, true, 5), (19, true, 5), (20, true, 5), (21, true, 45), (22, true, 5), (24, true, 10), (26, true, 10), (27, true, 10), (35, true, 5), (36, true, 5), (37, true, 10), (38, true, 10), (39, true, 3), (40, true, 3), (41, true, 25), (42, true, 5), (43, true, 15), (44, true, 4), (45, true, 2), (46, true, 20), (48, true, 10), (50, true, 20), (51, true, 5), (52, true, 5), (53, true, 4), (54, true, 2), (55, true, 1), (57, true, 5), (59, true, 1), (60, true, 4), (62, true, 5), (63, true, 5), (64, true, 5), (65, true, 5), (66, false, 45), (67, false, 25), (68, true, 5), (69, true, 5), (70, false, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t2_sparse13_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t2_leaf27 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(457, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(457, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t2_sparse13)
    (cert := [(0, true, 6), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 4), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (10, true, 10), (13, true, 10), (14, true, 10), (17, true, 4), (19, true, 10), (21, true, 40), (23, true, 10), (25, true, 10), (27, true, 10), (28, true, 10), (29, true, 10), (30, true, 10), (31, true, 10), (32, true, 10), (33, true, 10), (34, true, 45), (36, true, 10), (37, true, 10), (38, true, 10), (40, true, 4), (41, true, 35), (43, true, 20), (45, true, 4), (46, true, 20), (47, true, 5), (49, true, 5), (50, true, 20), (51, true, 10), (54, true, 4), (56, true, 2), (58, true, 2), (60, true, 4), (61, true, 1), (62, true, 10), (63, true, 10), (65, true, 10), (66, false, 40), (67, false, 35), (70, true, 101)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t2_sparse13_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
