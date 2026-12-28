import ProofLab.Erdos1011N41S10A5L5R63J37T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R63J37t2_sparse3)
    (cert := [(0, true, 60), (3, true, 60), (4, true, 60), (5, true, 60), (6, true, 60), (15, true, 60), (16, true, 60), (17, true, 60), (18, true, 110), (19, true, 18), (21, true, 18), (22, true, 18), (23, true, 60), (24, true, 60), (25, true, 40), (26, true, 10), (28, true, 18), (29, true, 60), (30, true, 30), (32, true, 60), (33, true, 20), (34, true, 60), (35, true, 50), (36, true, 60), (37, true, 12), (38, true, 6), (42, true, 18), (45, true, 2178), (49, true, 18), (51, true, 18), (53, true, 170), (54, true, 12), (55, true, 6), (57, true, 170), (61, true, 170), (62, true, 12), (64, true, 6), (66, true, 18), (67, true, 18), (70, true, 170), (71, true, 12), (72, true, 6), (75, true, 170), (77, true, 170), (80, true, 18), (82, true, 18), (84, true, 60), (85, true, 60), (86, true, 50), (87, true, 18), (89, true, 30), (90, true, 60), (91, true, 60), (92, true, 20), (93, true, 10), (94, true, 60), (96, true, 60), (97, true, 40), (98, true, 6), (99, true, 12), (101, true, 18), (103, true, 18), (106, true, 340), (107, true, 18), (112, true, 340), (115, true, 340), (117, true, 18), (120, true, 18), (121, true, 67), (124, true, 60), (125, true, 60), (128, false, 2178)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R63J37t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R63J37t2_sparse3)
    (cert := [(1, true, 110), (2, true, 6), (3, true, 110), (5, true, 110), (7, true, 110), (8, true, 104), (9, true, 22), (10, true, 902), (11, true, 110), (12, true, 110), (13, true, 1692), (14, true, 110), (16, true, 110), (20, true, 68), (21, true, 68), (22, true, 68), (23, true, 88), (27, true, 68), (31, true, 88), (35, true, 88), (37, true, 36), (38, true, 32), (39, true, 6), (40, true, 20), (41, true, 42), (43, true, 1692), (44, true, 1582), (46, true, 902), (47, true, 792), (48, true, 68), (50, true, 68), (52, true, 88), (56, true, 68), (58, true, 88), (59, true, 22), (60, true, 66), (63, true, 68), (65, true, 68), (68, true, 68), (69, true, 88), (73, true, 68), (74, true, 66), (76, true, 22), (78, true, 88), (79, true, 42), (80, true, 10), (81, true, 16), (83, true, 68), (84, true, 88), (88, true, 68), (89, true, 66), (90, true, 22), (95, true, 66), (96, true, 22), (99, true, 42), (100, true, 26), (102, true, 68), (104, true, 68), (105, true, 198), (108, true, 68), (109, true, 110), (110, true, 44), (111, true, 44), (113, true, 110), (114, true, 44), (116, true, 44), (118, true, 68), (119, true, 2), (120, true, 42), (122, true, 11), (123, true, 110), (124, true, 110), (125, true, 110), (126, true, 1692), (127, false, 1582), (128, true, 902), (129, false, 792)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R63J37t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
