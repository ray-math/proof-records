import ProofLab.Erdos1011N41S10A5L5R63J37T2Sparse11

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t2_leaf22 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1061, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1061, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R63J37t2_sparse11)
    (cert := [(0, true, 60), (1, true, 60), (2, true, 60), (3, true, 470), (5, true, 60), (6, true, 60), (7, true, 60), (8, true, 60), (9, true, 60), (13, true, 90), (14, true, 42), (15, true, 42), (16, true, 24), (17, true, 18), (18, true, 150), (20, true, 42), (22, true, 90), (23, true, 60), (24, true, 150), (25, true, 36), (26, true, 6), (27, true, 42), (28, true, 530), (29, true, 750), (30, true, 420), (31, true, 1110), (32, true, 60), (33, true, 530), (34, true, 360), (35, true, 690), (36, true, 42), (37, true, 30), (38, true, 12), (39, true, 60), (40, true, 30), (41, true, 60), (42, true, 42), (43, true, 60), (44, true, 60), (45, true, 30), (47, true, 150), (48, true, 42), (49, true, 42), (50, true, 470), (56, true, 42), (58, true, 150), (59, true, 42), (60, true, 50), (62, true, 100), (63, true, 150), (64, true, 24), (66, true, 18), (67, true, 42), (69, true, 150), (70, true, 42), (72, true, 90), (73, true, 60), (74, true, 60), (75, true, 60), (76, true, 30), (77, true, 18), (78, true, 24), (79, true, 42), (81, true, 50), (84, true, 250), (85, true, 42), (87, true, 300), (90, true, 300), (91, true, 24), (93, true, 18), (95, true, 42), (96, true, 33), (97, true, 60), (98, true, 60), (99, true, 750), (100, true, 420), (101, true, 1110), (102, false, 360), (103, true, 590), (104, false, 42), (105, true, 530), (106, false, 690), (107, false, 470)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R63J37t2_sparse11_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t2_leaf23 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1061, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1061, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R63J37t2_sparse11)
    (cert := [(0, true, 6), (2, true, 6), (3, true, 7), (4, true, 6), (6, true, 6), (8, true, 6), (9, true, 6), (10, true, 13), (11, true, 6), (12, true, 7), (14, true, 6), (15, true, 6), (17, true, 6), (19, true, 6), (20, true, 6), (21, true, 6), (24, true, 6), (25, true, 6), (27, true, 6), (29, true, 43), (30, true, 60), (31, true, 104), (32, true, 13), (34, true, 54), (35, true, 37), (36, true, 6), (37, true, 6), (41, true, 6), (42, true, 6), (45, true, 3), (46, true, 3), (47, true, 6), (48, true, 6), (49, true, 6), (51, true, 13), (52, true, 13), (53, true, 13), (54, true, 13), (55, true, 13), (56, true, 6), (57, true, 6), (59, true, 6), (61, true, 6), (63, true, 6), (65, true, 6), (67, true, 6), (68, true, 6), (71, true, 6), (73, true, 6), (75, true, 6), (78, true, 6), (79, true, 6), (80, true, 7), (82, true, 1), (83, true, 4), (85, true, 6), (86, true, 1), (88, true, 4), (89, true, 7), (90, true, 12), (92, true, 6), (94, true, 3), (97, true, 6), (99, true, 43), (100, true, 60), (101, true, 104), (102, false, 54), (103, true, 13), (104, false, 6), (106, false, 37), (107, true, 65)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R63J37t2_sparse11_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
