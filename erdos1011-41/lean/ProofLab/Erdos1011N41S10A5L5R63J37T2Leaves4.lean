import ProofLab.Erdos1011N41S10A5L5R63J37T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R63J37t2_sparse4)
    (cert := [(0, true, 110), (1, true, 66), (2, true, 110), (3, true, 110), (4, true, 110), (5, true, 110), (6, true, 1206), (7, true, 110), (8, true, 110), (9, true, 110), (10, true, 766), (11, true, 110), (12, true, 110), (14, true, 44), (15, true, 44), (16, true, 22), (17, true, 22), (18, true, 44), (19, true, 10), (20, true, 44), (21, true, 54), (24, true, 54), (25, true, 44), (26, true, 44), (27, true, 1206), (28, true, 1096), (29, true, 766), (30, true, 110), (31, true, 110), (32, true, 656), (35, true, 44), (37, true, 44), (39, true, 50), (40, true, 4), (41, true, 44), (42, true, 54), (46, true, 2), (47, true, 52), (48, true, 22), (49, true, 22), (50, true, 44), (51, true, 44), (53, true, 54), (54, true, 44), (55, true, 54), (58, true, 52), (59, true, 2), (60, true, 44), (61, true, 44), (63, true, 54), (64, true, 44), (66, true, 54), (67, true, 54), (69, true, 44), (70, true, 44), (71, true, 44), (73, true, 50), (74, true, 4), (75, true, 110), (77, true, 44), (78, true, 164), (81, true, 110), (82, true, 54), (83, true, 44), (84, true, 10), (86, true, 34), (87, true, 11), (88, true, 110), (89, true, 110), (90, true, 110), (91, true, 1206), (92, false, 1096), (93, true, 766), (94, true, 220), (95, false, 656)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R63J37t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R63J37t2_sparse4)
    (cert := [(4, true, 22), (13, true, 6), (18, true, 6), (22, true, 6), (23, true, 6), (27, true, 30), (29, true, 30), (31, true, 16), (33, true, 16), (34, true, 30), (36, true, 22), (38, true, 6), (43, true, 4), (44, true, 2), (45, true, 6), (52, true, 6), (56, true, 6), (57, true, 6), (62, true, 6), (65, true, 6), (68, true, 6), (72, true, 4), (76, true, 8), (79, true, 12), (80, true, 12), (85, true, 3), (91, true, 30), (93, true, 30), (94, true, 16), (95, true, 16), (96, false, 30), (97, false, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R63J37t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
