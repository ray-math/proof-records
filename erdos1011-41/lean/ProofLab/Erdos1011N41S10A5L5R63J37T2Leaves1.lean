import ProofLab.Erdos1011N41S10A5L5R63J37T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R63J37t2_sparse1)
    (cert := [(0, true, 42), (1, true, 10), (2, true, 16), (3, true, 42), (4, true, 42), (5, true, 42), (6, true, 42), (7, true, 32), (8, true, 26), (9, true, 42), (10, true, 42), (11, true, 40), (12, true, 2), (13, true, 42), (14, true, 42), (15, true, 84), (16, true, 10), (17, true, 10), (18, true, 10), (19, true, 126), (21, true, 4), (22, true, 6), (23, true, 42), (24, true, 42), (25, true, 42), (26, true, 42), (27, true, 42), (28, true, 42), (30, true, 10), (31, true, 10), (32, true, 630), (33, true, 462), (38, true, 126), (39, true, 10), (42, true, 8), (43, true, 2), (45, true, 126), (46, true, 10), (48, true, 84), (49, true, 42), (51, true, 126), (52, true, 10), (53, true, 10), (54, true, 10), (55, true, 126), (56, true, 10), (57, true, 42), (58, true, 84), (59, true, 126), (60, true, 2), (61, true, 8), (62, true, 6), (63, true, 4), (65, true, 126), (66, true, 10), (67, true, 42), (68, true, 42), (69, true, 42), (70, true, 126), (71, true, 10), (72, true, 10), (73, true, 10), (74, true, 128), (76, true, 124), (77, true, 10), (78, true, 42), (80, true, 210), (81, true, 252), (82, true, 10), (83, true, 10), (84, true, 53), (85, true, 42), (86, true, 42), (87, true, 42), (88, false, 630), (89, true, 126), (91, false, 462)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R63J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(814, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(814, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R63J37t2_sparse1)
    (cert := [(5, true, 10), (15, true, 2), (20, true, 2), (25, true, 2), (29, true, 2), (32, true, 10), (34, true, 8), (35, true, 10), (36, true, 10), (37, true, 10), (38, true, 8), (40, true, 8), (41, true, 10), (44, true, 2), (47, true, 2), (50, true, 10), (51, true, 2), (55, true, 2), (58, true, 2), (59, true, 2), (64, true, 2), (67, true, 2), (70, true, 2), (75, true, 4), (79, true, 4), (81, true, 4), (84, true, 1), (88, false, 10), (89, true, 28), (90, true, 18), (91, true, 18), (92, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R63J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
