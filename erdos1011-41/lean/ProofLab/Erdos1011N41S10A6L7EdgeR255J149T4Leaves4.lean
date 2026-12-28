import ProofLab.Erdos1011N41S10A6L7EdgeR255J149T4Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R255J149t4_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 4 ++ [⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1382, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 4 ++ [⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1382, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R255J149t4_sparse4)
    (cert := [(0, true, 126), (1, true, 42), (2, true, 126), (3, true, 42), (4, true, 42), (5, true, 126), (6, true, 49), (7, true, 28), (8, true, 126), (9, true, 112), (10, true, 126), (11, true, 126), (12, true, 126), (13, true, 14), (14, true, 14), (15, true, 14), (16, true, 14), (17, true, 14), (18, true, 14), (19, true, 14), (20, true, 14), (21, true, 21), (22, true, 21), (23, true, 14), (24, true, 14), (25, true, 21), (26, true, 14), (27, true, 14), (28, true, 14), (29, true, 14), (30, true, 21), (31, true, 14), (32, true, 14), (33, true, 14), (34, true, 48), (35, true, 14), (36, true, 14), (37, true, 14), (38, true, 14), (39, true, 63), (40, true, 112), (41, true, 112), (42, true, 126), (43, true, 77), (44, true, 14), (45, true, 21), (46, true, 21), (47, true, 14), (48, true, 14), (49, true, 21), (50, true, 14), (51, true, 14), (52, true, 14), (53, true, 14), (54, true, 21), (55, true, 14), (56, true, 14), (57, true, 14), (58, true, 48), (59, true, 14), (60, true, 14), (61, true, 14), (62, true, 14), (63, true, 14), (64, true, 91), (65, true, 42), (66, true, 42), (67, true, 91), (68, true, 14), (69, true, 7), (70, true, 35), (71, true, 14), (72, true, 48), (73, true, 91), (74, true, 42), (75, true, 14), (76, true, 42), (77, true, 14), (78, true, 14), (79, true, 42), (80, true, 14), (81, true, 14), (82, true, 7), (83, true, 28), (84, true, 105), (85, true, 42), (86, true, 42), (87, true, 21), (88, true, 14), (89, true, 48), (90, true, 14), (91, true, 32), (92, true, 16), (93, true, 14), (94, true, 48), (95, true, 32), (96, true, 16), (97, true, 112), (98, true, 14), (99, true, 14), (100, true, 14), (101, true, 14), (102, true, 14), (103, true, 21), (104, true, 13), (105, true, 22), (106, true, 126), (107, true, 112), (108, true, 84), (109, true, 112), (110, true, 112), (111, true, 14), (112, true, 175), (114, true, 315)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R255J149t4_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
