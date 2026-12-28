import ProofLab.Erdos1011N41S9A5L5R63J37T2Sparse14

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t2_leaf28 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(430, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(430, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t2_sparse14)
    (cert := [(0, true, 3), (1, true, 3), (2, true, 3), (3, true, 27), (5, true, 3), (6, true, 3), (7, true, 24), (8, true, 3), (9, true, 6), (11, true, 6), (13, true, 3), (14, true, 3), (16, true, 3), (17, true, 1), (18, true, 3), (19, true, 24), (20, true, 48), (21, true, 6), (23, true, 6), (25, true, 24), (28, true, 6), (29, true, 2), (30, true, 2), (32, true, 3), (33, true, 3), (34, true, 3), (35, true, 3), (37, true, 6), (38, true, 2), (41, true, 2), (42, true, 3), (43, true, 27), (44, true, 3), (45, true, 12), (48, true, 1), (49, true, 3), (50, true, 12), (52, true, 3), (54, true, 3), (56, true, 12), (57, true, 3), (58, true, 3), (59, true, 1), (60, true, 1), (61, true, 2), (64, true, 3), (65, true, 1), (66, true, 1), (67, true, 2), (69, true, 3), (70, true, 3), (71, true, 24), (72, false, 48), (73, true, 33), (74, false, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t2_sparse14_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t2_leaf29 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(430, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(430, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t2_sparse14)
    (cert := [(0, true, 3), (2, true, 3), (3, true, 27), (4, true, 3), (5, true, 3), (6, true, 3), (8, true, 3), (10, true, 6), (12, true, 6), (13, true, 3), (14, true, 3), (15, true, 3), (17, true, 1), (18, true, 3), (20, true, 24), (21, true, 3), (22, true, 3), (23, true, 3), (24, true, 3), (26, true, 24), (27, true, 24), (28, true, 6), (30, true, 3), (31, true, 1), (32, true, 6), (34, true, 6), (36, true, 24), (37, true, 6), (39, true, 2), (40, true, 2), (42, true, 3), (43, true, 3), (44, true, 27), (46, true, 12), (47, true, 3), (49, true, 1), (51, true, 12), (53, true, 3), (55, true, 3), (56, true, 12), (57, true, 3), (58, true, 3), (61, true, 2), (62, true, 2), (63, true, 1), (64, true, 3), (66, true, 1), (67, true, 2), (68, true, 3), (70, true, 3), (72, false, 24), (73, true, 33), (74, true, 48), (75, false, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t2_sparse14_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
