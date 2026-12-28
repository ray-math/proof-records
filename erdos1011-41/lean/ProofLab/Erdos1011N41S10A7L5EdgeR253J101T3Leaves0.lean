import ProofLab.Erdos1011N41S10A7L5EdgeR253J101T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R253J101t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 253 101 3 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 253 101 3 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R253J101t3_sparse0)
    (cert := [(3, true, 9), (5, true, 18), (6, true, 18), (7, true, 225), (10, true, 18), (11, true, 18), (12, true, 18), (13, true, 72), (14, true, 18), (15, true, 18), (16, true, 18), (17, true, 18), (18, true, 18), (19, true, 18), (20, true, 18), (23, true, 3), (24, true, 42), (25, true, 18), (26, true, 9), (27, true, 18), (28, true, 9), (29, true, 18), (30, true, 35), (31, true, 10), (32, true, 45), (35, true, 45), (36, true, 207), (39, true, 27), (40, true, 29), (41, true, 16), (42, true, 45), (43, true, 13), (44, true, 61), (45, true, 61), (47, true, 45), (49, true, 135), (52, true, 27), (54, true, 27), (55, true, 9), (56, true, 18), (57, true, 18), (58, true, 9), (60, true, 27), (63, true, 117), (64, true, 45), (65, true, 26), (66, true, 32), (67, true, 61), (68, true, 16), (69, true, 43), (70, true, 43), (71, true, 27), (72, true, 18), (73, true, 18), (74, true, 9), (75, true, 18), (76, true, 18), (80, false, 207)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R253J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R253J101t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 253 101 3 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 253 101 3 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R253J101t3_sparse0)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 10), (3, true, 14), (4, true, 14), (7, true, 7), (8, true, 7), (9, true, 7), (10, true, 14), (11, true, 14), (12, true, 7), (14, true, 14), (15, true, 14), (16, true, 14), (17, true, 14), (18, true, 14), (19, true, 14), (20, true, 14), (21, true, 7), (22, true, 7), (24, true, 7), (25, true, 7), (29, true, 4), (31, true, 7), (33, true, 7), (34, true, 7), (37, true, 14), (38, true, 4), (40, true, 7), (42, true, 7), (44, true, 14), (45, true, 7), (46, true, 7), (48, true, 7), (49, true, 14), (50, true, 2), (51, true, 2), (53, true, 4), (56, true, 4), (57, true, 4), (59, true, 4), (61, true, 14), (62, true, 4), (64, true, 7), (66, true, 7), (67, true, 14), (71, true, 4), (72, true, 3), (73, true, 4), (75, true, 14), (76, true, 14), (77, true, 14), (80, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R253J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
