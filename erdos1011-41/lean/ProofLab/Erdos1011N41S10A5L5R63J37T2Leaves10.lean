import ProofLab.Erdos1011N41S10A5L5R63J37T2Sparse10

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t2_leaf20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R63J37t2_sparse10)
    (cert := [(1, true, 22), (2, true, 52), (3, true, 220), (4, true, 220), (7, true, 1452), (8, true, 168), (9, true, 220), (11, true, 220), (12, true, 220), (13, true, 220), (16, true, 220), (18, true, 138), (19, true, 138), (20, true, 138), (22, true, 198), (24, true, 138), (25, true, 22), (27, true, 176), (28, true, 176), (30, true, 22), (31, true, 82), (32, true, 56), (33, true, 138), (35, true, 3052), (36, true, 220), (37, true, 4284), (38, true, 1232), (41, true, 2832), (42, true, 138), (43, true, 138), (44, true, 198), (46, true, 138), (48, true, 198), (50, true, 198), (52, true, 138), (53, true, 138), (54, true, 30), (55, true, 108), (56, true, 198), (58, true, 138), (59, true, 198), (61, true, 198), (62, true, 26), (63, true, 112), (64, true, 138), (65, true, 198), (69, true, 138), (70, true, 198), (72, true, 44), (73, true, 154), (75, true, 60), (77, true, 78), (78, true, 82), (79, true, 52), (80, true, 4), (82, true, 138), (84, true, 418), (88, true, 138), (89, true, 22), (90, true, 220), (91, true, 44), (92, true, 22), (93, true, 110), (94, true, 22), (96, true, 66), (97, true, 220), (98, true, 110), (99, true, 138), (100, true, 17), (101, true, 82), (103, true, 11), (104, true, 220), (105, true, 220), (106, true, 220), (108, true, 3272), (109, true, 4284), (110, false, 2832), (111, false, 1232)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R63J37t2_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t2_leaf21 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1061, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1061, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R63J37t2_sparse10)
    (cert := [(0, true, 22), (1, true, 11), (2, true, 11), (5, true, 22), (6, true, 122), (10, true, 22), (12, true, 22), (13, true, 22), (14, true, 22), (15, true, 22), (17, true, 22), (18, true, 11), (19, true, 11), (21, true, 11), (22, true, 11), (23, true, 3), (24, true, 11), (26, true, 8), (27, true, 6), (29, true, 14), (31, true, 11), (33, true, 11), (34, true, 100), (35, true, 132), (36, true, 22), (37, true, 132), (39, true, 22), (40, true, 122), (41, true, 110), (42, true, 11), (43, true, 11), (45, true, 14), (46, true, 11), (47, true, 14), (49, true, 8), (50, true, 6), (51, true, 11), (53, true, 11), (55, true, 11), (57, true, 14), (58, true, 11), (60, true, 14), (61, true, 14), (62, true, 11), (64, true, 11), (66, true, 12), (67, true, 2), (68, true, 11), (71, true, 14), (73, true, 8), (74, true, 6), (76, true, 11), (81, true, 11), (83, true, 8), (85, true, 22), (86, true, 4), (87, true, 2), (88, true, 11), (90, true, 36), (95, true, 22), (97, true, 14), (99, true, 11), (101, true, 3), (102, true, 8), (104, true, 22), (105, true, 22), (106, true, 22), (108, true, 154), (109, true, 132), (110, false, 110), (111, true, 144), (112, false, 11), (113, false, 100)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R63J37t2_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
