import ProofLab.Erdos1011N41S10A5L5R127J97T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J97t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 97 2 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 97 2 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J97t2_sparse1)
    (cert := [(0, true, 86), (1, true, 38), (2, true, 86), (3, true, 86), (5, true, 86), (6, true, 86), (7, true, 86), (8, true, 86), (9, true, 86), (10, true, 86), (11, true, 8), (12, true, 48), (13, true, 48), (14, true, 48), (15, true, 48), (16, true, 40), (17, true, 54), (18, true, 86), (19, true, 242), (21, true, 86), (22, true, 48), (24, true, 36), (25, true, 12), (26, true, 40), (27, true, 8), (29, true, 48), (31, true, 62), (32, true, 32), (33, true, 48), (35, true, 48), (36, true, 2), (37, true, 46), (39, true, 48), (40, true, 8), (41, true, 86), (43, true, 142), (47, true, 38), (48, true, 66), (50, true, 38), (51, true, 38), (52, true, 84), (54, true, 20), (55, true, 2), (56, true, 86), (57, true, 38), (59, true, 18), (60, true, 2), (61, true, 2), (62, true, 8), (63, true, 86), (65, true, 86), (66, true, 8), (67, true, 16), (68, true, 78), (69, true, 1), (70, true, 46), (72, true, 86), (73, true, 86), (74, true, 86), (75, true, 86), (77, true, 86), (78, true, 86), (79, false, 242)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J97t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J97t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 97 2 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 97 2 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J97t2_sparse1)
    (cert := [(0, true, 11), (1, true, 13), (2, true, 24), (3, true, 24), (4, true, 24), (5, true, 24), (6, true, 24), (9, true, 24), (10, true, 24), (11, true, 4), (12, true, 11), (13, true, 11), (14, true, 11), (15, true, 11), (16, true, 7), (17, true, 21), (18, true, 24), (20, true, 24), (21, true, 24), (23, true, 11), (24, true, 11), (26, true, 11), (28, true, 11), (30, true, 9), (31, true, 16), (32, true, 3), (34, true, 11), (35, true, 11), (37, true, 11), (38, true, 11), (40, true, 4), (41, true, 24), (42, true, 13), (44, true, 24), (45, true, 2), (46, true, 2), (47, true, 13), (49, true, 13), (50, true, 11), (51, true, 13), (52, true, 24), (53, true, 2), (56, true, 24), (57, true, 13), (58, true, 2), (62, true, 4), (63, true, 24), (64, true, 4), (65, true, 24), (67, true, 4), (68, true, 24), (70, true, 11), (71, true, 3), (72, true, 24), (73, true, 24), (74, true, 24), (75, true, 24), (77, true, 24), (78, true, 24), (79, true, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J97t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
