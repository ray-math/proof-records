import ProofLab.Erdos1011N41S10A5L5R63J37T3Sparse12

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t3_leaf24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 3 ++ [⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 3 ++ [⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R63J37t3_sparse12)
    (cert := [(0, true, 21), (4, true, 21), (5, true, 21), (8, true, 120), (12, true, 21), (13, true, 77), (14, true, 21), (15, true, 9), (16, true, 9), (17, true, 21), (18, true, 18), (19, true, 12), (24, true, 21), (25, true, 9), (26, true, 15), (27, true, 3), (28, true, 12), (30, true, 12), (31, true, 18), (32, true, 21), (33, true, 21), (34, true, 21), (35, true, 120), (36, true, 99), (38, true, 279), (39, true, 21), (40, true, 30), (41, true, 30), (43, true, 30), (44, true, 30), (45, true, 30), (46, true, 30), (48, true, 30), (49, true, 30), (50, true, 30), (53, true, 30), (54, true, 30), (55, true, 30), (56, true, 6), (57, true, 3), (58, true, 21), (59, true, 21), (60, true, 21), (61, true, 21), (62, true, 21), (63, true, 14), (66, true, 30), (67, true, 21), (68, true, 21), (69, true, 21), (70, true, 14), (71, true, 21), (73, true, 21), (74, true, 21), (75, true, 21), (76, true, 7), (77, true, 7), (78, true, 21), (79, true, 30), (80, true, 30), (81, true, 19), (83, true, 21), (84, true, 21), (85, true, 21), (86, true, 162), (87, true, 21), (88, false, 279), (89, false, 99)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R63J37t3_sparse12_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t3_leaf25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 3 ++ [⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 3 ++ [⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R63J37t3_sparse12)
    (cert := [(0, true, 6), (1, true, 10), (2, true, 18), (3, true, 14), (4, true, 22), (5, true, 22), (6, true, 12), (7, true, 4), (8, true, 22), (9, true, 18), (10, true, 12), (11, true, 22), (12, true, 22), (13, true, 44), (15, true, 10), (17, true, 10), (20, true, 8), (21, true, 2), (22, true, 2), (23, true, 4), (24, true, 4), (29, true, 10), (31, true, 10), (32, true, 22), (33, true, 22), (34, true, 22), (35, true, 22), (37, true, 22), (38, true, 78), (39, true, 22), (40, true, 10), (41, true, 10), (42, true, 10), (44, true, 10), (45, true, 10), (46, true, 10), (47, true, 10), (49, true, 10), (50, true, 10), (51, true, 8), (52, true, 2), (54, true, 10), (55, true, 10), (58, true, 10), (61, true, 8), (62, true, 22), (63, true, 22), (64, true, 14), (65, true, 10), (67, true, 4), (68, true, 10), (70, true, 8), (71, true, 22), (72, true, 22), (73, true, 22), (74, true, 22), (75, true, 22), (79, true, 10), (80, true, 10), (81, true, 23), (82, true, 16), (83, true, 22), (84, true, 22), (85, true, 22), (86, true, 66), (87, true, 22), (88, false, 78), (89, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R63J37t3_sparse12_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
