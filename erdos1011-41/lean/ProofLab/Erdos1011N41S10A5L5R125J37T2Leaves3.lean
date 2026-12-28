import ProofLab.Erdos1011N41S10A5L5R125J37T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J37t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 37 2 ++ [⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 37 2 ++ [⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R125J37t2_sparse3)
    (cert := [(1, true, 10), (2, true, 10), (3, true, 42), (5, true, 32), (6, true, 330), (7, true, 32), (8, true, 42), (9, true, 18), (10, true, 10), (11, true, 42), (12, true, 42), (15, true, 24), (16, true, 42), (17, true, 24), (19, true, 24), (20, true, 42), (22, true, 32), (23, true, 18), (24, true, 12), (26, true, 36), (27, true, 42), (28, true, 42), (29, true, 288), (30, true, 42), (33, true, 42), (34, true, 42), (35, true, 66), (37, true, 66), (39, true, 32), (42, true, 24), (44, true, 42), (46, true, 66), (47, true, 66), (49, true, 20), (50, true, 2), (51, true, 10), (53, true, 30), (54, true, 36), (56, true, 10), (57, true, 22), (58, true, 66), (59, true, 132), (60, true, 42), (62, true, 6), (64, true, 18), (65, true, 42), (67, true, 48), (68, true, 42), (69, true, 22), (70, true, 10), (72, true, 32), (75, true, 32), (77, true, 42), (80, true, 24), (81, true, 90), (82, true, 42), (84, true, 32), (85, true, 1), (87, true, 32), (88, true, 42), (89, true, 84), (90, false, 288), (92, true, 42), (93, true, 84)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R125J37t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J37t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 37 2 ++ [⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 37 2 ++ [⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R125J37t2_sparse3)
    (cert := [(0, true, 98), (2, true, 98), (4, true, 98), (6, true, 770), (8, true, 98), (9, true, 42), (11, true, 49), (12, true, 49), (13, true, 49), (14, true, 49), (15, true, 56), (16, true, 98), (17, true, 56), (18, true, 84), (20, true, 70), (21, true, 56), (22, true, 50), (23, true, 98), (25, true, 56), (27, true, 98), (28, true, 98), (29, true, 672), (31, true, 98), (32, true, 98), (35, true, 154), (36, true, 14), (37, true, 42), (38, true, 98), (40, true, 98), (41, true, 8), (43, true, 98), (45, true, 56), (46, true, 154), (47, true, 56), (48, true, 98), (51, true, 16), (52, true, 90), (54, true, 154), (55, true, 98), (56, true, 8), (58, true, 154), (59, true, 308), (61, true, 28), (62, true, 84), (63, true, 42), (66, true, 98), (67, true, 210), (69, true, 98), (71, true, 8), (72, true, 98), (73, true, 8), (74, true, 90), (76, true, 16), (78, true, 42), (79, true, 14), (80, true, 98), (81, true, 308), (83, true, 29), (84, true, 48), (86, true, 98), (87, true, 98), (89, true, 196), (90, false, 672), (91, true, 196)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R125J37t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
