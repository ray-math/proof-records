import ProofLab.Erdos1011N41S10A5L5R255J229T5Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J229t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 5 ++ [⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 5 ++ [⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J229t5_sparse0)
    (cert := [(1, true, 20), (2, true, 20), (3, true, 20), (4, true, 20), (5, true, 20), (6, true, 20), (7, true, 20), (8, true, 20), (10, true, 18), (11, true, 10), (12, true, 10), (13, true, 10), (15, true, 18), (16, true, 14), (17, true, 2), (18, true, 2), (19, true, 18), (20, true, 18), (21, true, 18), (22, true, 10), (23, true, 160), (25, true, 10), (26, true, 10), (28, true, 18), (30, true, 18), (33, true, 18), (35, true, 14), (36, true, 4), (38, true, 18), (40, true, 12), (41, true, 12), (42, true, 6), (43, true, 12), (44, true, 12), (45, true, 6), (46, true, 2), (47, true, 22), (48, true, 10), (49, true, 10), (50, true, 10), (52, true, 20), (54, true, 18), (56, true, 18), (58, true, 12), (60, true, 6), (61, true, 18), (64, true, 18), (66, true, 18), (67, true, 18), (70, true, 6), (71, true, 8), (72, true, 2), (73, true, 2), (74, true, 18), (77, true, 2), (78, true, 16), (80, true, 9), (81, true, 1), (82, true, 20), (84, true, 20), (85, true, 20), (86, true, 20), (87, true, 20), (88, true, 2), (89, true, 20), (90, false, 160)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J229t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J229t5_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 5 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(553, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 5 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(553, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J229t5_sparse0)
    (cert := [(0, true, 170), (1, true, 170), (2, true, 170), (3, true, 170), (5, true, 170), (6, true, 170), (7, true, 170), (8, true, 170), (9, true, 90), (11, true, 85), (12, true, 85), (13, true, 85), (14, true, 60), (15, true, 30), (16, true, 80), (18, true, 10), (22, true, 85), (24, true, 170), (25, true, 85), (26, true, 85), (27, true, 30), (29, true, 60), (31, true, 90), (32, true, 90), (34, true, 50), (37, true, 40), (39, true, 90), (40, true, 102), (41, true, 102), (42, true, 51), (43, true, 85), (44, true, 85), (45, true, 85), (47, true, 170), (48, true, 102), (49, true, 102), (50, true, 51), (51, true, 17), (52, true, 187), (53, true, 90), (55, true, 20), (57, true, 70), (59, true, 90), (62, true, 90), (63, true, 90), (65, true, 90), (68, true, 20), (69, true, 70), (73, true, 90), (75, true, 80), (76, true, 10), (77, true, 50), (79, true, 40), (80, true, 45), (81, true, 40), (83, true, 170), (84, true, 170), (85, true, 170), (86, true, 170), (87, true, 80), (88, true, 170), (89, true, 170), (90, true, 170), (93, false, 90), (98, false, 90), (99, false, 90)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J229t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
