import ProofLab.Erdos1011N41S10A5L5R63J37T2Sparse17

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t2_leaf34 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(686, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(686, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R63J37t2_sparse17)
    (cert := [(1, true, 48), (2, true, 46), (3, true, 46), (4, true, 48), (5, true, 48), (7, true, 383), (8, true, 2), (10, true, 48), (11, true, 27), (12, true, 2), (13, true, 19), (14, true, 48), (15, true, 38), (16, true, 48), (17, true, 383), (19, true, 11), (20, true, 19), (21, true, 27), (22, true, 48), (24, true, 2), (25, true, 2), (26, true, 2), (28, true, 96), (31, true, 2), (32, true, 20), (33, true, 10), (34, true, 37), (35, true, 29), (36, true, 96), (38, true, 2), (40, true, 2), (43, true, 911), (44, true, 1246), (45, true, 48), (46, true, 335), (51, true, 863), (52, true, 2), (54, true, 48), (55, true, 48), (56, true, 48), (57, true, 2), (59, true, 96), (61, true, 2), (63, true, 96), (66, true, 96), (67, true, 2), (68, true, 2), (71, true, 2), (72, true, 68), (73, true, 28), (77, true, 2), (79, true, 27), (80, true, 48), (81, true, 21), (82, true, 96), (84, true, 2), (86, true, 2), (88, true, 96), (90, true, 2), (91, true, 28), (92, true, 68), (94, true, 48), (95, true, 48), (96, true, 2), (98, true, 2), (100, true, 2), (103, true, 192), (105, true, 2), (107, true, 192), (108, true, 192), (109, true, 2), (111, true, 2), (112, true, 46), (113, true, 48), (114, true, 48), (115, true, 48), (117, true, 911), (118, true, 1246), (119, true, 48), (120, true, 48), (121, true, 96), (122, false, 863), (123, false, 335)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R63J37t2_sparse17_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t2_leaf35 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(686, (1 : Int))], none, some (0 : Int)⟩, ⟨[(814, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(686, (1 : Int))], none, some (0 : Int)⟩, ⟨[(814, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R63J37t2_sparse17)
    (cert := [(0, true, 16), (2, true, 16), (3, true, 16), (6, true, 16), (7, true, 54), (9, true, 16), (12, true, 16), (14, true, 16), (15, true, 12), (16, true, 16), (18, true, 14), (22, true, 2), (23, true, 4), (25, true, 4), (27, true, 4), (29, true, 18), (30, true, 4), (32, true, 18), (36, true, 18), (37, true, 4), (39, true, 4), (41, true, 90), (42, true, 16), (44, true, 144), (45, true, 16), (47, true, 70), (48, true, 70), (49, true, 70), (50, true, 70), (51, true, 74), (53, true, 4), (54, true, 70), (55, true, 16), (58, true, 4), (60, true, 18), (62, true, 4), (64, true, 18), (65, true, 54), (66, true, 18), (67, true, 4), (69, true, 4), (70, true, 4), (74, true, 16), (75, true, 2), (76, true, 4), (78, true, 4), (81, true, 14), (82, true, 18), (83, true, 4), (85, true, 4), (87, true, 18), (89, true, 4), (91, true, 2), (93, true, 16), (94, true, 2), (95, true, 16), (97, true, 4), (99, true, 4), (101, true, 4), (102, true, 20), (104, true, 16), (105, true, 4), (106, true, 36), (108, true, 36), (110, true, 4), (111, true, 4), (112, true, 5), (113, true, 16), (114, true, 16), (116, true, 90), (117, true, 16), (118, true, 144), (119, true, 16), (120, true, 70), (121, true, 16), (122, false, 74), (123, true, 280), (124, false, 54)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R63J37t2_sparse17_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
