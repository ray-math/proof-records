import ProofLab.Erdos1011N41S9A5L5R63J37T2Sparse20

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t2_leaf40 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(422, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(422, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t2_sparse20)
    (cert := [(0, true, 2), (1, true, 14), (2, true, 14), (3, true, 2), (4, true, 12), (5, true, 14), (6, true, 14), (7, true, 8), (8, true, 52), (9, true, 2), (10, true, 12), (12, true, 2), (13, true, 2), (14, true, 6), (15, true, 2), (16, true, 6), (19, true, 6), (20, true, 2), (21, true, 2), (22, true, 6), (24, true, 6), (25, true, 4), (26, true, 114), (27, true, 14), (28, true, 2), (29, true, 52), (30, true, 14), (31, true, 14), (32, true, 14), (33, true, 14), (34, true, 2), (35, true, 38), (39, true, 6), (40, true, 2), (41, true, 2), (42, true, 16), (43, true, 6), (44, true, 2), (45, true, 6), (47, true, 6), (49, true, 2), (50, true, 2), (51, true, 16), (52, true, 2), (53, true, 2), (54, true, 4), (55, true, 14), (56, true, 2), (57, true, 16), (58, true, 20), (61, true, 2), (62, true, 8), (63, true, 10), (66, true, 2), (67, true, 4), (70, true, 12), (71, true, 16), (73, true, 6), (74, true, 1), (75, true, 14), (76, true, 12), (77, true, 12), (80, true, 14), (81, true, 52), (82, true, 28), (83, true, 22), (84, false, 114), (85, false, 44)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t2_sparse20_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t2_leaf41 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(422, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(436, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(422, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(436, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t2_sparse20)
    (cert := [(1, true, 2), (2, true, 13), (3, true, 2), (5, true, 2), (9, true, 2), (11, true, 4), (14, true, 6), (17, true, 1), (18, true, 5), (19, true, 6), (22, true, 2), (23, true, 2), (24, true, 2), (26, true, 22), (27, true, 22), (29, true, 33), (30, true, 2), (31, true, 2), (32, true, 13), (33, true, 13), (36, true, 13), (37, true, 13), (38, true, 20), (42, true, 6), (43, true, 6), (46, true, 6), (47, true, 2), (48, true, 4), (51, true, 6), (53, true, 1), (54, true, 8), (55, true, 3), (57, true, 6), (59, true, 12), (60, true, 11), (61, true, 12), (64, true, 2), (65, true, 4), (68, true, 2), (69, true, 2), (70, true, 2), (71, true, 6), (72, true, 3), (75, true, 2), (77, true, 2), (80, true, 22), (81, true, 33), (82, true, 4), (83, true, 20), (84, false, 22), (85, true, 20), (87, false, 17), (88, false, 26)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t2_sparse20_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
