import ProofLab.Erdos1011N41S10A6L7EdgeR255J149T4Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R255J149t4_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R255J149t4_sparse1)
    (cert := [(0, true, 196), (1, true, 364), (2, true, 385), (3, true, 91), (4, true, 189), (5, true, 140), (6, true, 385), (7, true, 77), (8, true, 217), (9, true, 385), (10, true, 224), (11, true, 749), (12, true, 364), (13, true, 364), (14, true, 749), (15, true, 385), (16, true, 385), (17, true, 21), (18, true, 21), (19, true, 21), (20, true, 21), (21, true, 21), (22, true, 21), (23, true, 7), (24, true, 14), (25, true, 21), (26, true, 21), (27, true, 21), (28, true, 21), (29, true, 21), (30, true, 21), (31, true, 21), (32, true, 21), (33, true, 21), (34, true, 211), (35, true, 21), (36, true, 21), (37, true, 21), (38, true, 21), (39, true, 21), (40, true, 364), (41, true, 21), (45, true, 385), (46, true, 21), (47, true, 21), (48, true, 21), (49, true, 364), (50, true, 21), (51, true, 21), (52, true, 21), (53, true, 21), (54, true, 21), (55, true, 211), (56, true, 21), (57, true, 21), (58, true, 21), (59, true, 21), (60, true, 21), (61, true, 21), (62, true, 364), (63, true, 364), (64, true, 364), (65, true, 364), (66, true, 21), (67, true, 211), (68, true, 364), (69, true, 364), (70, true, 21), (71, true, 21), (72, true, 728), (73, true, 21), (74, true, 21), (75, true, 21), (76, true, 21), (77, true, 174), (78, true, 37), (79, true, 211), (80, true, 21), (81, true, 116), (82, true, 95), (83, true, 211), (84, true, 364), (85, true, 364), (86, true, 21), (87, true, 21), (88, true, 21), (89, true, 21), (90, true, 21), (91, true, 7), (92, true, 14), (93, true, 211), (94, true, 153), (95, true, 364), (96, true, 385), (97, true, 364), (98, true, 728), (99, true, 364), (100, true, 21), (102, false, 364), (104, true, 385), (105, true, 364)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R255J149t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R255J149t4_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R255J149t4_sparse1)
    (cert := [(11, true, 1), (14, true, 1), (40, true, 1), (42, true, 1), (43, true, 1), (44, true, 1), (98, true, 1), (102, false, 1), (103, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R255J149t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
