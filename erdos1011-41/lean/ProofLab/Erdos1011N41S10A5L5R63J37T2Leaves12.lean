import ProofLab.Erdos1011N41S10A5L5R63J37T2Sparse12

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t2_leaf24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1061, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1061, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R63J37t2_sparse12)
    (cert := [(0, true, 60), (4, true, 60), (6, true, 60), (8, true, 60), (10, true, 60), (13, true, 60), (16, true, 60), (18, true, 60), (20, true, 110), (21, true, 21), (24, true, 21), (25, true, 21), (27, true, 30), (28, true, 60), (29, true, 60), (30, true, 20), (31, true, 21), (32, true, 60), (33, true, 60), (34, true, 40), (35, true, 10), (36, true, 60), (37, true, 60), (39, true, 50), (40, true, 21), (41, true, 9), (42, true, 12), (45, true, 60), (51, true, 3), (53, true, 18), (54, true, 2100), (58, true, 21), (60, true, 170), (61, true, 12), (63, true, 9), (66, true, 170), (68, true, 170), (69, true, 21), (70, true, 21), (73, true, 3), (74, true, 18), (75, true, 30), (76, true, 60), (77, true, 60), (78, true, 10), (79, true, 10), (81, true, 21), (82, true, 60), (83, true, 60), (85, true, 50), (86, true, 60), (87, true, 60), (88, true, 50), (89, true, 3), (90, true, 18), (91, true, 21), (93, true, 170), (95, true, 21), (97, true, 170), (99, true, 170), (101, true, 21), (102, true, 21), (105, true, 340), (106, true, 18), (107, true, 3), (110, true, 340), (113, true, 340), (116, true, 21), (117, true, 21), (118, true, 64), (121, true, 60), (125, true, 60), (129, false, 21), (132, false, 2100)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R63J37t2_sparse12_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t2_leaf25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1061, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1061, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R63J37t2_sparse12)
    (cert := [(0, true, 22), (1, true, 132), (2, true, 132), (3, true, 110), (5, true, 22), (7, true, 132), (9, true, 132), (11, true, 132), (12, true, 132), (13, true, 132), (14, true, 110), (15, true, 132), (16, true, 132), (17, true, 22), (19, true, 88), (22, true, 22), (23, true, 22), (26, true, 22), (28, true, 38), (31, true, 22), (35, true, 38), (38, true, 38), (40, true, 22), (43, true, 22), (44, true, 132), (45, true, 132), (46, true, 132), (47, true, 132), (48, true, 132), (49, true, 812), (50, true, 132), (52, true, 22), (55, true, 812), (56, true, 680), (57, true, 22), (59, true, 38), (62, true, 22), (64, true, 18), (65, true, 20), (67, true, 38), (69, true, 22), (71, true, 22), (72, true, 22), (77, true, 34), (79, true, 4), (80, true, 22), (84, true, 38), (86, true, 38), (89, true, 22), (91, true, 22), (92, true, 38), (94, true, 22), (96, true, 38), (98, true, 38), (100, true, 22), (103, true, 22), (104, true, 170), (106, true, 22), (108, true, 114), (109, true, 56), (111, true, 56), (112, true, 74), (114, true, 40), (115, true, 22), (117, true, 19), (119, true, 3), (120, true, 44), (121, true, 132), (122, true, 132), (123, true, 132), (125, true, 264), (126, true, 132), (128, true, 944), (129, false, 22), (130, true, 132), (131, true, 132), (132, true, 812), (133, false, 680)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R63J37t2_sparse12_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
