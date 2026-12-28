import ProofLab.Erdos1011N41S10A5L5R127J101T8Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t8_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 8 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 8 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t8_sparse0)
    (cert := [(0, true, 18), (1, true, 18), (2, true, 18), (3, true, 18), (5, true, 18), (6, true, 18), (7, true, 18), (8, true, 18), (9, true, 18), (10, true, 2), (11, true, 18), (15, true, 18), (16, true, 10), (18, true, 10), (20, true, 2), (21, true, 8), (23, true, 18), (24, true, 18), (26, true, 18), (28, true, 18), (29, true, 198), (31, true, 18), (34, true, 10), (35, true, 10), (37, true, 10), (39, true, 18), (42, true, 18), (45, true, 18), (47, true, 18), (50, true, 10), (51, true, 2), (52, true, 8), (53, true, 10), (56, true, 18), (58, true, 18), (60, true, 18), (63, true, 18), (64, true, 8), (65, true, 18), (67, true, 4), (70, true, 18), (71, true, 8), (72, true, 6), (73, true, 16), (75, true, 16), (76, true, 8), (77, true, 2), (78, true, 4), (81, true, 18), (83, true, 18), (85, true, 18), (86, true, 18), (88, true, 18), (90, true, 9), (91, true, 1), (92, true, 18), (93, true, 18), (94, true, 18), (95, true, 18), (103, false, 198)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J101t8_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t8_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 8 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 8 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t8_sparse0)
    (cert := [(1, true, 198), (2, true, 198), (4, true, 198), (6, true, 198), (7, true, 198), (8, true, 198), (9, true, 198), (10, true, 244), (11, true, 144), (12, true, 18), (13, true, 18), (14, true, 180), (16, true, 198), (17, true, 23), (18, true, 198), (19, true, 23), (20, true, 198), (21, true, 23), (22, true, 180), (24, true, 180), (25, true, 180), (27, true, 180), (30, true, 1800), (32, true, 180), (33, true, 46), (34, true, 175), (35, true, 23), (36, true, 198), (37, true, 198), (38, true, 23), (40, true, 180), (41, true, 54), (43, true, 108), (44, true, 18), (46, true, 180), (47, true, 90), (48, true, 90), (49, true, 1602), (50, true, 221), (52, true, 221), (53, true, 175), (54, true, 46), (55, true, 180), (57, true, 180), (59, true, 180), (61, true, 36), (62, true, 144), (65, true, 175), (66, true, 152), (68, true, 336), (69, true, 180), (71, true, 175), (73, true, 175), (74, true, 313), (79, true, 663), (80, true, 180), (82, true, 18), (83, true, 162), (84, true, 180), (86, true, 180), (87, true, 18), (88, true, 108), (89, true, 54), (90, true, 90), (91, true, 131), (92, true, 198), (93, true, 198), (94, true, 198), (95, true, 198), (102, false, 1602), (103, true, 1800)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J101t8_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
