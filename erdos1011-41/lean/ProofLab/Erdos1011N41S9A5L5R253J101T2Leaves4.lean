import ProofLab.Erdos1011N41S9A5L5R253J101T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R253J101t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(492, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(492, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R253J101t2_sparse4)
    (cert := [(1, true, 2), (2, true, 2), (3, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 12), (12, true, 7), (13, true, 7), (14, true, 7), (15, true, 3), (16, true, 3), (23, true, 87), (25, true, 7), (26, true, 21), (28, true, 7), (29, true, 5), (30, true, 26), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 2), (44, true, 7), (45, true, 21), (47, true, 3), (48, true, 3), (50, true, 2), (51, true, 16), (53, true, 12), (54, true, 2), (65, true, 7), (71, true, 2), (96, false, 87)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R253J101t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R253J101t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(492, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(488, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(492, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(488, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R253J101t2_sparse4)
    (cert := [(0, true, 1), (4, true, 1), (5, true, 1), (17, true, 1), (18, true, 1), (19, true, 1), (20, true, 1), (21, true, 1), (22, true, 1), (24, true, 5), (27, true, 14), (31, true, 1), (32, true, 3), (33, true, 1), (34, true, 1), (35, true, 1), (43, true, 1), (46, true, 4), (48, true, 1), (49, true, 6), (52, true, 1), (55, true, 1), (56, true, 1), (57, true, 2), (58, true, 1), (59, true, 1), (60, true, 1), (61, true, 1), (62, true, 1), (63, true, 1), (64, true, 1), (66, true, 1), (67, true, 1), (68, true, 1), (69, true, 1), (70, true, 1), (72, true, 1), (73, true, 1), (74, true, 1), (75, true, 1), (76, true, 1), (77, true, 1), (78, true, 1), (79, true, 1), (80, true, 1), (81, true, 1), (82, true, 1), (83, true, 1), (84, true, 1), (85, true, 1), (86, true, 1), (87, true, 1), (88, true, 1), (89, true, 1), (90, true, 5), (91, true, 3), (92, true, 1), (93, true, 7), (94, false, 1), (95, false, 1), (97, false, 4), (98, false, 2), (99, false, 14)])
    (bcert := [(1126, false, 1), (1134, false, 1), (1142, false, 1), (1158, false, 1), (1166, false, 1), (1190, false, 1), (1198, false, 1), (1222, false, 1), (1230, false, 1), (1254, false, 1), (1262, false, 1), (1270, false, 1), (1286, false, 1), (1294, false, 1), (1318, false, 1), (1326, false, 1), (1350, false, 1), (1358, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R253J101t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
