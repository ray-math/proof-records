import ProofLab.Erdos1011N41S9A5L5R255J101T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R255J101t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 101 3 ++ [⟨[(374, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 101 3 ++ [⟨[(374, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R255J101t3_sparse0)
    (cert := [(0, true, 12), (1, true, 41), (2, true, 5), (3, true, 10), (4, true, 48), (5, true, 7), (6, true, 43), (7, true, 38), (8, true, 144), (9, true, 5), (10, true, 5), (11, true, 5), (12, true, 5), (13, true, 5), (14, true, 5), (15, true, 5), (16, true, 5), (17, true, 5), (18, true, 5), (19, true, 5), (20, true, 3), (21, true, 2), (22, true, 5), (23, true, 5), (24, true, 5), (25, true, 2), (26, true, 3), (27, true, 5), (28, true, 5), (29, true, 2), (30, true, 3), (32, true, 192), (33, true, 48), (34, true, 5), (35, true, 53), (36, true, 15), (37, true, 73), (38, true, 159), (39, true, 5), (41, true, 5), (42, true, 5), (43, true, 5), (44, true, 5), (45, true, 5), (47, true, 5), (48, true, 5), (49, true, 5), (50, true, 5), (52, true, 5), (53, true, 48), (54, true, 48), (55, true, 48), (56, true, 48), (57, true, 5), (58, true, 5), (59, true, 5), (60, true, 5), (61, true, 48), (62, true, 53), (63, true, 5), (64, true, 48), (65, true, 53), (66, true, 139), (67, true, 192), (68, true, 1), (69, true, 4), (70, true, 5), (71, true, 5), (72, true, 5), (73, true, 5), (74, true, 5), (75, true, 5), (76, true, 5), (77, true, 5), (78, true, 5), (79, true, 5), (80, true, 5), (81, true, 96), (83, true, 53), (84, true, 53), (85, true, 46), (86, true, 53), (87, true, 53), (88, true, 48), (89, true, 5), (90, false, 351)])
    (bcert := [(364, false, 144), (366, false, 124), (372, false, 119), (484, false, 192), (486, false, 192), (492, false, 91), (494, false, 144)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R255J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R255J101t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 101 3 ++ [⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 101 3 ++ [⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R255J101t3_sparse0)
    (cert := [(8, true, 2), (31, true, 6), (40, true, 1), (46, true, 1), (51, true, 1), (53, true, 3), (82, true, 1), (92, false, 6)])
    (bcert := [(201, false, 1), (358, false, 1), (364, false, 1), (372, false, 1), (456, false, 1), (484, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R255J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
