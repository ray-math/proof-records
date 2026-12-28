import ProofLab.Erdos1011N41S10A5L5R255J101T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2 ++ [⟨[(998, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2 ++ [⟨[(998, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J101t2_sparse1)
    (cert := [(0, true, 15), (1, true, 110), (2, true, 110), (4, true, 15), (5, true, 125), (8, true, 235), (10, true, 60), (11, true, 65), (12, true, 125), (13, true, 125), (14, true, 50), (15, true, 60), (16, true, 75), (17, true, 65), (18, true, 125), (19, true, 60), (21, true, 5), (22, true, 49), (23, true, 65), (24, true, 65), (25, true, 65), (26, true, 49), (27, true, 49), (28, true, 49), (29, true, 49), (31, true, 125), (32, true, 54), (33, true, 65), (34, true, 125), (35, true, 65), (36, true, 1255), (38, true, 65), (40, true, 65), (41, true, 49), (42, true, 49), (43, true, 49), (44, true, 49), (45, true, 179), (47, true, 65), (48, true, 105), (50, true, 90), (51, true, 49), (52, true, 60), (54, true, 135), (55, true, 130), (58, true, 60), (59, true, 60), (60, true, 75), (61, true, 27), (62, true, 22), (63, true, 49), (64, true, 179), (66, true, 49), (67, true, 49), (68, true, 179), (70, true, 49), (71, true, 27), (72, true, 27), (73, true, 125), (75, true, 179), (76, true, 40), (77, true, 155), (79, true, 175), (82, true, 130), (84, true, 65), (85, true, 125), (86, true, 5), (87, true, 65), (88, true, 49), (89, true, 16), (90, true, 125), (91, true, 125), (92, true, 125), (93, true, 76), (94, true, 125), (95, true, 125), (96, false, 305), (97, false, 130), (98, true, 125), (99, false, 1255)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2 ++ [⟨[(998, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2 ++ [⟨[(998, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J101t2_sparse1)
    (cert := [(0, true, 4), (1, true, 4), (3, true, 4), (5, true, 9), (6, true, 4), (7, true, 4), (9, true, 2), (13, true, 4), (14, true, 4), (17, true, 4), (18, true, 4), (20, true, 4), (23, true, 2), (24, true, 2), (25, true, 2), (30, true, 4), (33, true, 2), (34, true, 4), (35, true, 2), (37, true, 4), (38, true, 2), (39, true, 7), (40, true, 2), (46, true, 4), (47, true, 2), (49, true, 6), (53, true, 6), (55, true, 2), (56, true, 1), (57, true, 1), (58, true, 2), (59, true, 2), (60, true, 2), (65, true, 4), (69, true, 4), (71, true, 4), (74, true, 4), (76, true, 2), (77, true, 2), (78, true, 2), (80, true, 1), (81, true, 3), (83, true, 2), (85, true, 4), (87, true, 2), (89, true, 2), (90, true, 4), (91, true, 4), (96, false, 4), (97, false, 4), (98, true, 4), (99, true, 4), (100, false, 7)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
