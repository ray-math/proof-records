import ProofLab.Erdos1011N41S10A5L5R255J101T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2 ++ [⟨[(998, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2 ++ [⟨[(998, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J101t2_sparse3)
    (cert := [(0, true, 30), (1, true, 20), (2, true, 30), (3, true, 10), (5, true, 20), (7, true, 10), (9, true, 30), (11, true, 30), (12, true, 30), (13, true, 30), (14, true, 30), (15, true, 15), (16, true, 5), (17, true, 30), (19, true, 15), (20, true, 15), (21, true, 15), (26, true, 5), (28, true, 20), (29, true, 15), (30, true, 15), (31, true, 15), (32, true, 15), (38, true, 25), (39, true, 180), (42, true, 18), (43, true, 18), (44, true, 9), (46, true, 15), (47, true, 15), (48, true, 15), (49, true, 30), (50, true, 18), (51, true, 18), (52, true, 9), (53, true, 3), (54, true, 33), (62, true, 15), (63, true, 10), (66, true, 25), (70, true, 20), (71, true, 5), (73, true, 15), (74, true, 10), (76, true, 45), (77, true, 30), (78, true, 15), (79, true, 30), (80, true, 15), (81, true, 10), (82, true, 5), (85, true, 30), (87, true, 10), (88, true, 30), (89, true, 30), (90, true, 30), (91, false, 30), (93, false, 195)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J101t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2 ++ [⟨[(998, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2 ++ [⟨[(998, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J101t2_sparse3)
    (cert := [(1, true, 20), (2, true, 20), (4, true, 20), (6, true, 20), (7, true, 20), (8, true, 20), (9, true, 20), (10, true, 20), (12, true, 20), (13, true, 20), (14, true, 20), (18, true, 1), (22, true, 1), (23, true, 1), (24, true, 1), (25, true, 1), (27, true, 18), (28, true, 3), (33, true, 1), (34, true, 1), (35, true, 1), (36, true, 1), (37, true, 3), (38, true, 18), (40, true, 80), (41, true, 60), (43, true, 20), (45, true, 1), (46, true, 20), (51, true, 20), (54, true, 20), (55, true, 20), (56, true, 60), (57, true, 20), (58, true, 20), (59, true, 1), (60, true, 1), (61, true, 18), (62, true, 3), (64, true, 1), (65, true, 1), (67, true, 3), (68, true, 18), (69, true, 1), (70, true, 16), (72, true, 5), (73, true, 13), (74, true, 8), (75, true, 20), (83, true, 1), (84, true, 9), (85, true, 20), (86, true, 20), (87, true, 20), (88, true, 19), (89, true, 20), (90, true, 20), (92, true, 140), (93, true, 80), (94, false, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J101t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
