import ProofLab.Erdos1011N41S8L5R127J37T2Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t2_sparse6)
    (cert := [(0, true, 10), (2, true, 28), (4, true, 28), (5, true, 28), (7, true, 28), (8, true, 28), (9, true, 28), (10, true, 2), (11, true, 18), (17, true, 20), (18, true, 28), (19, true, 26), (24, true, 10), (32, true, 84), (33, true, 22), (34, true, 18), (35, true, 80), (38, true, 14), (39, true, 22), (40, true, 14), (41, true, 18), (43, true, 18), (44, true, 48), (46, true, 10), (50, true, 10), (51, true, 22), (53, true, 8), (54, true, 6), (57, true, 10), (58, true, 14), (61, true, 14), (63, true, 2), (64, true, 6), (65, true, 6), (66, true, 14), (68, true, 10), (71, true, 10), (72, true, 6), (74, true, 18), (75, true, 16), (77, true, 2), (82, true, 2), (84, true, 2), (85, true, 5), (86, true, 8), (87, true, 28), (89, true, 28), (111, true, 48), (113, false, 84), (114, true, 26), (115, false, 102)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t2_sparse6)
    (cert := [(0, true, 138), (1, true, 156), (3, true, 134), (4, true, 272), (6, true, 122), (7, true, 268), (9, true, 134), (10, true, 72), (12, true, 206), (13, true, 130), (14, true, 8), (15, true, 134), (16, true, 4), (17, true, 268), (18, true, 268), (19, true, 138), (20, true, 546), (21, true, 130), (22, true, 4), (23, true, 4), (25, true, 240), (26, true, 4), (27, true, 134), (28, true, 4), (29, true, 4), (30, true, 8), (31, true, 4), (32, true, 2668), (33, true, 106), (34, true, 332), (36, true, 268), (37, true, 6), (39, true, 106), (40, true, 6), (41, true, 332), (42, true, 138), (43, true, 68), (44, true, 538), (45, true, 236), (47, true, 4), (48, true, 8), (49, true, 32), (50, true, 66), (51, true, 106), (52, true, 4), (55, true, 6), (56, true, 240), (59, true, 6), (60, true, 4), (62, true, 6), (65, true, 6), (66, true, 6), (67, true, 4), (69, true, 240), (70, true, 4), (71, true, 110), (73, true, 446), (76, true, 4), (78, true, 140), (79, true, 4), (80, true, 4), (81, true, 4), (82, true, 10), (83, true, 3), (86, true, 100), (87, true, 142), (88, true, 62), (89, true, 134), (90, true, 126), (91, true, 4), (92, true, 4), (93, true, 4), (94, true, 4), (95, true, 8), (96, true, 4), (97, true, 4), (98, true, 8), (99, true, 4), (100, true, 4), (101, true, 8), (102, true, 4), (103, true, 8), (104, true, 4), (105, true, 4), (106, true, 4), (107, true, 4), (108, true, 4), (109, true, 4), (110, true, 4), (111, true, 536), (112, false, 546), (113, false, 2668), (114, true, 138), (115, true, 162)])
    (bcert := [(1252, false, 4), (1253, false, 4), (1254, false, 4), (1256, false, 4), (1260, false, 4), (1262, false, 4), (1268, false, 4), (1270, false, 4), (1284, false, 4), (1288, false, 4), (1316, false, 4), (1318, false, 4), (1324, false, 4), (1326, false, 4), (1332, false, 4), (1334, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
