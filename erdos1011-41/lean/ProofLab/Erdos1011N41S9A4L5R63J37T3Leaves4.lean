import ProofLab.Erdos1011N41S9A4L5R63J37T3Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R63J37t3_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 63 37 3 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(297, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 63 37 3 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(297, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R63J37t3_sparse4)
    (cert := [(0, true, 80), (3, true, 32), (4, true, 48), (5, true, 80), (9, true, 80), (10, true, 80), (11, true, 80), (12, true, 80), (13, true, 48), (15, true, 32), (16, true, 48), (18, true, 6), (20, true, 16), (22, true, 16), (23, true, 6), (24, true, 80), (25, true, 220), (30, true, 86), (31, true, 16), (33, true, 16), (34, true, 16), (35, true, 80), (36, true, 80), (37, true, 80), (38, true, 74), (39, true, 12), (40, true, 16), (41, true, 86), (43, true, 80), (44, true, 6), (45, true, 16), (47, true, 16), (48, true, 68), (49, true, 18), (50, true, 16), (53, true, 54), (54, true, 32), (56, true, 12), (57, true, 74), (59, true, 16), (62, true, 16), (63, true, 16), (67, true, 172), (68, true, 16), (69, true, 102), (70, true, 70), (73, true, 68), (75, true, 42), (76, true, 62), (77, true, 16), (78, true, 16), (79, true, 27), (82, true, 80), (83, true, 80), (84, true, 48), (86, false, 16), (88, true, 240), (89, false, 306)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R63J37t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R63J37t3_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 63 37 3 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(297, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 63 37 3 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(297, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R63J37t3_sparse4)
    (cert := [(1, true, 56), (2, true, 56), (5, true, 70), (6, true, 56), (7, true, 37), (8, true, 5), (10, true, 56), (14, true, 56), (17, true, 14), (19, true, 19), (20, true, 6), (21, true, 6), (22, true, 19), (23, true, 28), (26, true, 70), (27, true, 70), (28, true, 70), (29, true, 28), (31, true, 25), (32, true, 25), (34, true, 25), (35, true, 56), (36, true, 56), (37, true, 70), (39, true, 28), (40, true, 25), (42, true, 28), (43, true, 28), (45, true, 25), (46, true, 25), (48, true, 28), (51, true, 24), (52, true, 1), (55, true, 28), (57, true, 28), (58, true, 25), (60, true, 7), (61, true, 12), (62, true, 6), (63, true, 25), (64, true, 5), (65, true, 70), (66, true, 9), (68, true, 25), (71, true, 42), (72, true, 42), (73, true, 56), (74, true, 28), (77, true, 25), (80, true, 25), (81, true, 3), (82, true, 56), (86, false, 25), (88, true, 182), (89, true, 182)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R63J37t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
