import ProofLab.Erdos1011N41S10A6L5StarR127J97T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J97t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 97 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 97 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J97t2_sparse1)
    (cert := [(0, true, 8), (1, true, 8), (4, true, 8), (5, true, 8), (6, true, 8), (8, true, 8), (9, true, 8), (10, true, 8), (13, true, 8), (14, true, 8), (15, true, 8), (16, true, 3), (17, true, 3), (18, true, 3), (19, true, 3), (20, true, 8), (21, true, 8), (25, true, 8), (26, true, 120), (27, true, 112), (30, true, 3), (31, true, 3), (32, true, 3), (34, true, 3), (35, true, 16), (37, true, 3), (38, true, 3), (39, true, 3), (40, true, 3), (41, true, 16), (42, true, 8), (43, true, 5), (44, true, 2), (46, true, 4), (47, true, 8), (48, true, 5), (49, true, 5), (50, true, 1), (51, true, 2), (52, true, 8), (53, true, 5), (54, true, 4), (55, true, 8), (56, true, 5), (57, true, 2), (58, true, 4), (59, true, 16), (60, true, 8), (61, true, 8), (62, true, 16), (65, true, 32), (67, true, 3), (69, true, 5), (70, true, 8), (71, true, 8), (72, true, 120), (73, true, 8), (80, true, 128), (82, false, 112)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J97t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J97t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 97 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 97 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J97t2_sparse1)
    (cert := [(0, true, 6), (2, true, 6), (3, true, 6), (4, true, 6), (5, true, 6), (6, true, 6), (7, true, 6), (8, true, 18), (9, true, 6), (10, true, 4), (11, true, 4), (12, true, 6), (16, true, 5), (17, true, 5), (18, true, 5), (19, true, 5), (22, true, 6), (23, true, 18), (24, true, 12), (25, true, 6), (26, true, 6), (28, true, 42), (29, true, 3), (30, true, 2), (31, true, 5), (32, true, 1), (33, true, 4), (34, true, 5), (36, true, 1), (37, true, 4), (38, true, 5), (39, true, 5), (40, true, 5), (42, true, 3), (45, true, 6), (46, true, 6), (47, true, 6), (48, true, 1), (49, true, 7), (50, true, 1), (53, true, 15), (55, true, 6), (56, true, 1), (57, true, 8), (63, true, 6), (64, true, 2), (66, true, 2), (68, true, 5), (70, true, 6), (71, true, 6), (72, true, 6), (73, true, 6), (74, false, 6), (76, false, 18), (78, false, 12), (80, true, 12), (82, true, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J97t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
