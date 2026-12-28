import ProofLab.Erdos1011N41S9A5L5R63J37T2Sparse19

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t2_leaf38 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(456, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(456, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t2_sparse19)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (5, true, 2), (7, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (15, true, 2), (18, true, 12), (19, true, 2), (20, true, 12), (21, true, 10), (26, true, 2), (27, true, 2), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 2), (38, true, 2), (41, true, 2), (42, true, 2), (44, true, 2), (45, true, 2), (49, true, 2), (53, true, 2), (56, true, 2), (60, true, 2), (63, true, 1), (64, true, 2), (66, true, 2), (67, true, 12), (68, true, 2), (70, true, 12), (71, false, 10), (72, true, 4), (73, true, 4), (75, true, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t2_sparse19_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t2_leaf39 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(422, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(422, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t2_sparse19)
    (cert := [(0, true, 6), (2, true, 6), (4, true, 6), (6, true, 6), (8, true, 6), (9, true, 6), (11, true, 6), (12, true, 6), (13, true, 6), (14, true, 6), (16, true, 3), (17, true, 2), (19, true, 36), (20, true, 24), (22, true, 6), (23, true, 6), (24, true, 30), (25, true, 6), (28, true, 6), (34, true, 5), (35, true, 6), (36, true, 6), (37, true, 6), (39, true, 1), (40, true, 4), (43, true, 12), (46, true, 3), (47, true, 2), (48, true, 6), (50, true, 6), (51, true, 6), (52, true, 6), (54, true, 6), (55, true, 6), (57, true, 4), (58, true, 1), (59, true, 5), (61, true, 2), (62, true, 1), (64, true, 6), (65, true, 6), (68, true, 36), (70, true, 24), (71, true, 12), (72, false, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t2_sparse19_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
