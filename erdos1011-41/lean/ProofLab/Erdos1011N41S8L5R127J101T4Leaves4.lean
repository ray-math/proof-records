import ProofLab.Erdos1011N41S8L5R127J101T4Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J101t4_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 4 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(174, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 4 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(174, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J101t4_sparse4)
    (cert := [(0, true, 122), (2, true, 36), (3, true, 122), (4, true, 102), (6, true, 122), (7, true, 156), (9, true, 122), (10, true, 122), (12, true, 48), (13, true, 4), (14, true, 16), (16, true, 4), (17, true, 122), (20, true, 118), (22, true, 274), (23, true, 4), (24, true, 274), (25, true, 152), (28, true, 48), (29, true, 4), (33, true, 4), (35, true, 48), (36, true, 4), (40, true, 4), (41, true, 48), (43, true, 4), (45, true, 48), (46, true, 74), (47, true, 70), (48, true, 26), (49, true, 4), (50, true, 118), (51, true, 8), (52, true, 82), (53, true, 4), (55, true, 82), (58, true, 126), (59, true, 17), (60, true, 4), (61, true, 40), (63, true, 122), (64, true, 122), (65, true, 122), (66, true, 122), (67, true, 90), (68, true, 122), (70, false, 16), (72, true, 122), (73, true, 74), (74, false, 430), (75, true, 244)])
    (bcert := [(102, false, 78), (108, false, 78), (110, false, 34), (116, false, 78), (230, false, 200), (236, false, 82)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J101t4_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J101t4_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 4 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 4 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J101t4_sparse4)
    (cert := [(0, true, 8), (1, true, 6), (3, true, 6), (4, true, 6), (5, true, 6), (8, true, 2), (11, true, 2), (12, true, 6), (15, true, 2), (17, true, 6), (18, true, 6), (19, true, 38), (20, true, 6), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 6), (26, true, 6), (27, true, 2), (28, true, 6), (30, true, 2), (31, true, 2), (32, true, 2), (34, true, 6), (37, true, 2), (38, true, 2), (39, true, 2), (41, true, 4), (42, true, 2), (44, true, 6), (46, true, 12), (50, true, 6), (54, true, 2), (56, true, 2), (57, true, 8), (62, true, 3), (63, true, 8), (64, true, 8), (65, true, 8), (66, true, 8), (67, true, 2), (68, true, 6), (69, true, 2), (72, true, 6), (75, false, 38)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J101t4_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
