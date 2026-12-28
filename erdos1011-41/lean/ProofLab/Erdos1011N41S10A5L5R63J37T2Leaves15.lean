import ProofLab.Erdos1011N41S10A5L5R63J37T2Sparse15

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t2_leaf30 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R63J37t2_sparse15)
    (cert := [(4, true, 198), (5, true, 198), (6, true, 198), (7, true, 198), (8, true, 198), (10, true, 198), (11, true, 198), (13, true, 198), (14, true, 198), (15, true, 198), (16, true, 110), (17, true, 162), (18, true, 108), (19, true, 18), (20, true, 36), (22, true, 162), (23, true, 88), (26, true, 162), (29, true, 88), (30, true, 88), (33, true, 36), (34, true, 126), (35, true, 162), (36, true, 2016), (37, true, 1056), (38, true, 1056), (39, true, 198), (40, true, 858), (42, true, 162), (44, true, 2016), (46, true, 1818), (47, true, 162), (49, true, 88), (50, true, 162), (52, true, 88), (53, true, 88), (56, true, 72), (57, true, 90), (58, true, 162), (59, true, 54), (61, true, 108), (63, true, 44), (64, true, 44), (65, true, 162), (67, true, 88), (69, true, 88), (71, true, 90), (72, true, 36), (73, true, 36), (74, true, 162), (75, true, 22), (77, true, 66), (78, true, 162), (80, true, 88), (81, true, 88), (83, true, 126), (84, true, 36), (86, true, 162), (87, true, 162), (88, true, 88), (89, true, 198), (90, true, 162), (91, true, 22), (92, true, 66), (93, true, 198), (94, true, 286), (98, true, 162), (100, true, 8), (101, true, 36), (103, true, 55), (105, true, 198), (107, true, 198), (109, true, 3072), (110, true, 1056), (111, true, 198), (112, true, 2016), (113, false, 1818), (114, false, 858)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R63J37t2_sparse15_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t2_leaf31 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R63J37t2_sparse15)
    (cert := [(0, true, 110), (1, true, 110), (2, true, 110), (3, true, 110), (4, true, 110), (5, true, 110), (7, true, 586), (9, true, 110), (10, true, 110), (11, true, 110), (12, true, 66), (13, true, 110), (17, true, 44), (21, true, 44), (22, true, 44), (24, true, 46), (25, true, 18), (26, true, 44), (27, true, 20), (28, true, 44), (31, true, 46), (32, true, 18), (33, true, 22), (34, true, 22), (35, true, 44), (36, true, 1136), (37, true, 110), (38, true, 110), (39, true, 110), (41, true, 110), (43, true, 44), (44, true, 1612), (45, true, 476), (46, true, 1026), (47, true, 44), (48, true, 64), (50, true, 44), (51, true, 64), (54, true, 64), (55, true, 44), (58, true, 44), (60, true, 44), (62, true, 64), (65, true, 44), (66, true, 26), (68, true, 38), (70, true, 64), (72, true, 22), (73, true, 22), (74, true, 44), (76, true, 64), (78, true, 44), (79, true, 64), (82, true, 64), (85, true, 44), (86, true, 44), (87, true, 44), (89, true, 174), (90, true, 44), (91, true, 46), (92, true, 54), (93, true, 74), (95, true, 110), (96, true, 18), (97, true, 46), (99, true, 44), (101, true, 20), (102, true, 24), (104, true, 11), (105, true, 110), (106, true, 110), (109, true, 1246), (110, true, 110), (111, true, 110), (112, true, 1612), (113, false, 1026), (114, true, 110), (115, false, 476)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R63J37t2_sparse15_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
