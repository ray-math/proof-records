import ProofLab.Erdos1011N41S10A5L5R255J101T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2 ++ [⟨[(998, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(1004, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2 ++ [⟨[(998, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(1004, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J101t2_sparse0)
    (cert := [(0, true, 50), (3, true, 50), (5, true, 36), (9, true, 50), (10, true, 50), (11, true, 14), (12, true, 50), (13, true, 50), (14, true, 50), (15, true, 90), (16, true, 7), (17, true, 70), (18, true, 70), (19, true, 70), (20, true, 7), (21, true, 7), (23, true, 7), (24, true, 7), (25, true, 29), (26, true, 25), (27, true, 43), (28, true, 50), (29, true, 70), (30, true, 580), (31, true, 70), (32, true, 70), (33, true, 70), (34, true, 7), (35, true, 7), (36, true, 7), (37, true, 7), (38, true, 147), (39, true, 70), (40, true, 46), (41, true, 136), (42, true, 28), (43, true, 7), (44, true, 50), (45, true, 50), (46, true, 110), (47, true, 50), (48, true, 90), (49, true, 36), (50, true, 36), (51, true, 138), (52, true, 56), (53, true, 7), (54, true, 7), (56, true, 147), (57, true, 7), (58, true, 7), (59, true, 147), (60, true, 7), (61, true, 147), (62, true, 25), (63, true, 29), (64, true, 43), (65, true, 50), (66, true, 150), (67, true, 60), (68, true, 100), (69, true, 70), (76, true, 70), (77, true, 50), (78, true, 90), (79, true, 70), (80, true, 7), (81, true, 63), (82, true, 50), (83, true, 50), (84, true, 50), (85, true, 43), (86, true, 50), (87, true, 50), (88, false, 240), (89, false, 196), (90, false, 580), (91, false, 210)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2 ++ [⟨[(998, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(1004, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2 ++ [⟨[(998, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(1004, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J101t2_sparse0)
    (cert := [(0, true, 20), (1, true, 4), (2, true, 75), (3, true, 20), (4, true, 10), (6, true, 20), (7, true, 16), (8, true, 10), (9, true, 20), (10, true, 20), (11, true, 20), (13, true, 20), (14, true, 20), (16, true, 8), (17, true, 10), (18, true, 10), (19, true, 10), (20, true, 8), (22, true, 8), (23, true, 8), (24, true, 8), (26, true, 4), (27, true, 12), (28, true, 12), (29, true, 10), (30, true, 215), (31, true, 10), (32, true, 10), (33, true, 10), (34, true, 8), (35, true, 8), (36, true, 8), (37, true, 8), (38, true, 28), (39, true, 10), (40, true, 30), (43, true, 8), (44, true, 10), (45, true, 10), (46, true, 10), (48, true, 20), (49, true, 10), (50, true, 10), (51, true, 10), (53, true, 8), (54, true, 4), (55, true, 4), (56, true, 28), (57, true, 8), (58, true, 8), (59, true, 28), (60, true, 8), (61, true, 28), (64, true, 8), (65, true, 20), (67, true, 30), (68, true, 65), (70, true, 20), (71, true, 75), (72, true, 45), (73, true, 65), (74, true, 5), (75, true, 5), (77, true, 20), (79, true, 10), (80, true, 8), (81, true, 2), (82, true, 20), (83, true, 20), (84, true, 20), (85, true, 12), (86, true, 20), (87, true, 20), (88, false, 85), (89, false, 20), (90, false, 215), (91, true, 185)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
