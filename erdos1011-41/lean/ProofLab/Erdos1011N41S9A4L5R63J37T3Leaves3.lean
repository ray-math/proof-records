import ProofLab.Erdos1011N41S9A4L5R63J37T3Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R63J37t3_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 63 37 3 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(297, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 63 37 3 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(297, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R63J37t3_sparse3)
    (cert := [(0, true, 8), (1, true, 2), (2, true, 1), (3, true, 8), (4, true, 3), (5, true, 6), (7, true, 8), (8, true, 8), (9, true, 5), (10, true, 8), (12, true, 8), (13, true, 3), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 7), (19, true, 1), (20, true, 6), (21, true, 7), (25, true, 3), (27, true, 3), (28, true, 8), (29, true, 34), (31, true, 3), (32, true, 7), (33, true, 3), (34, true, 7), (35, true, 7), (36, true, 3), (38, true, 3), (39, true, 7), (40, true, 3), (41, true, 7), (42, true, 6), (43, true, 1), (44, true, 3), (46, true, 3), (48, true, 3), (49, true, 15), (51, true, 2), (52, true, 1), (53, true, 1), (54, true, 8), (55, true, 6), (56, true, 1), (57, true, 2), (59, true, 2), (60, true, 8), (61, true, 2), (62, true, 2), (63, true, 1), (64, true, 3), (65, true, 1), (68, true, 8), (69, true, 5), (71, false, 3), (75, true, 8), (77, false, 34)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R63J37t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R63J37t3_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 63 37 3 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(297, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 63 37 3 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(297, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R63J37t3_sparse3)
    (cert := [(0, true, 14), (1, true, 6), (2, true, 9), (3, true, 14), (4, true, 14), (5, true, 8), (6, true, 5), (8, true, 14), (10, true, 14), (11, true, 14), (12, true, 14), (13, true, 5), (16, true, 5), (18, true, 14), (19, true, 14), (21, true, 14), (22, true, 14), (23, true, 14), (24, true, 2), (25, true, 3), (26, true, 1), (27, true, 4), (28, true, 14), (30, true, 14), (31, true, 5), (33, true, 5), (36, true, 1), (37, true, 4), (38, true, 5), (40, true, 5), (45, true, 5), (47, true, 5), (48, true, 5), (50, true, 14), (51, true, 5), (55, true, 14), (58, true, 14), (62, true, 4), (63, true, 1), (66, true, 5), (67, true, 2), (68, true, 14), (71, false, 5), (74, true, 28), (75, true, 14), (76, true, 42), (77, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R63J37t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
