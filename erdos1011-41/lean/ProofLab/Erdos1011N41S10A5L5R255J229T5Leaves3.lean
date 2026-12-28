import ProofLab.Erdos1011N41S10A5L5R255J229T5Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J229t5_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 5 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(553, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 5 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(553, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J229t5_sparse3)
    (cert := [(2, true, 190), (3, true, 190), (5, true, 190), (6, true, 190), (7, true, 190), (8, true, 190), (9, true, 190), (10, true, 190), (12, true, 70), (13, true, 95), (14, true, 95), (15, true, 95), (17, true, 70), (18, true, 60), (19, true, 10), (22, true, 190), (23, true, 190), (24, true, 20), (25, true, 50), (27, true, 70), (28, true, 95), (29, true, 190), (30, true, 95), (31, true, 95), (33, true, 70), (34, true, 70), (36, true, 70), (38, true, 50), (40, true, 20), (42, true, 70), (43, true, 114), (44, true, 114), (45, true, 57), (46, true, 95), (47, true, 95), (48, true, 95), (50, true, 190), (51, true, 114), (52, true, 114), (53, true, 57), (54, true, 19), (55, true, 209), (56, true, 70), (60, true, 70), (61, true, 70), (62, true, 40), (63, true, 30), (65, true, 70), (68, true, 70), (69, true, 70), (71, true, 40), (73, true, 30), (74, true, 70), (77, true, 20), (78, true, 50), (79, true, 35), (80, true, 60), (81, true, 190), (82, true, 190), (84, true, 190), (85, true, 190), (86, true, 190), (87, true, 120), (88, true, 190), (89, true, 190), (92, false, 70), (94, true, 380)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J229t5_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J229t5_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 5 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(553, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 5 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(553, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J229t5_sparse3)
    (cert := [(0, true, 190), (1, true, 190), (2, true, 190), (4, true, 190), (5, true, 190), (7, true, 190), (8, true, 190), (9, true, 190), (10, true, 190), (11, true, 70), (13, true, 95), (14, true, 95), (15, true, 95), (16, true, 50), (17, true, 20), (19, true, 70), (20, true, 190), (21, true, 190), (25, true, 70), (26, true, 20), (27, true, 50), (28, true, 95), (29, true, 190), (30, true, 95), (31, true, 95), (32, true, 70), (35, true, 70), (37, true, 70), (39, true, 70), (41, true, 20), (42, true, 50), (43, true, 114), (44, true, 114), (45, true, 57), (46, true, 114), (47, true, 114), (48, true, 57), (49, true, 19), (50, true, 209), (51, true, 95), (52, true, 95), (53, true, 95), (55, true, 190), (57, true, 10), (58, true, 60), (59, true, 70), (61, true, 70), (62, true, 70), (64, true, 70), (66, true, 30), (67, true, 40), (70, true, 70), (72, true, 20), (73, true, 50), (75, true, 70), (76, true, 70), (79, true, 35), (80, true, 60), (81, true, 190), (83, true, 190), (84, true, 190), (85, true, 190), (86, true, 120), (87, true, 190), (89, true, 190), (92, false, 70), (93, true, 380)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J229t5_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
