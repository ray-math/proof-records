import ProofLab.Erdos1011N41S9A5L5R63J37T2Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t2_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(430, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(430, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t2_sparse6)
    (cert := [(0, true, 9), (2, true, 49), (3, true, 1), (5, true, 9), (6, true, 49), (7, true, 1), (8, true, 9), (9, true, 10), (10, true, 10), (12, true, 1), (13, true, 1), (14, true, 2), (15, true, 10), (17, true, 2), (18, true, 10), (20, true, 10), (21, true, 2), (22, true, 2), (24, true, 4), (25, true, 8), (27, true, 99), (28, true, 49), (30, true, 2), (31, true, 49), (32, true, 10), (33, true, 10), (34, true, 10), (35, true, 2), (36, true, 10), (38, true, 39), (44, true, 10), (45, true, 2), (46, true, 2), (47, true, 12), (48, true, 10), (49, true, 2), (50, true, 10), (51, true, 10), (53, true, 2), (54, true, 2), (55, true, 12), (56, true, 2), (57, true, 20), (60, true, 2), (61, true, 12), (62, true, 20), (68, true, 10), (69, true, 10), (70, true, 10), (72, true, 2), (73, true, 12), (76, true, 6), (77, true, 6), (78, true, 1), (79, true, 4), (80, true, 10), (81, true, 9), (82, true, 10), (83, false, 99), (84, false, 10), (86, true, 49), (88, true, 49), (89, true, 20), (90, false, 39)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t2_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(430, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(436, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(430, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(436, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t2_sparse6)
    (cert := [(0, true, 2), (1, true, 2), (4, true, 2), (6, true, 13), (9, true, 2), (10, true, 2), (11, true, 4), (16, true, 6), (19, true, 6), (20, true, 6), (23, true, 2), (24, true, 2), (26, true, 2), (27, true, 22), (29, true, 22), (31, true, 33), (32, true, 6), (33, true, 2), (34, true, 2), (37, true, 6), (39, true, 7), (40, true, 13), (41, true, 13), (42, true, 7), (43, true, 20), (47, true, 6), (48, true, 6), (50, true, 6), (51, true, 2), (52, true, 4), (55, true, 6), (58, true, 1), (59, true, 11), (61, true, 6), (63, true, 1), (64, true, 2), (65, true, 9), (66, true, 11), (67, true, 12), (70, true, 2), (71, true, 4), (73, true, 6), (74, true, 2), (75, true, 2), (77, true, 2), (79, true, 3), (81, true, 2), (83, false, 22), (84, false, 17), (87, true, 22), (88, true, 33), (89, true, 4), (90, true, 40), (92, false, 26)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
