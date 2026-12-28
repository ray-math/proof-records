import ProofLab.Erdos1011N41S10A5L7R255J149T4Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t4_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 4 ++ [⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 4 ++ [⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t4_sparse1)
    (cert := [(0, true, 42), (1, true, 34), (2, true, 34), (3, true, 42), (5, true, 8), (6, true, 2), (8, true, 42), (9, true, 6), (10, true, 26), (11, true, 42), (13, true, 34), (14, true, 34), (15, true, 32), (17, true, 8), (18, true, 8), (19, true, 8), (20, true, 2), (21, true, 6), (22, true, 8), (23, true, 10), (24, true, 10), (25, true, 10), (26, true, 10), (27, true, 8), (28, true, 8), (29, true, 2), (30, true, 6), (31, true, 8), (32, true, 34), (35, true, 8), (36, true, 8), (37, true, 8), (38, true, 8), (39, true, 34), (40, true, 10), (42, true, 34), (43, true, 10), (44, true, 10), (45, true, 178), (46, true, 8), (47, true, 8), (48, true, 8), (49, true, 8), (51, true, 34), (52, true, 8), (53, true, 8), (54, true, 8), (55, true, 8), (56, true, 8), (57, true, 8), (58, true, 8), (59, true, 8), (60, true, 32), (61, true, 12), (62, true, 22), (63, true, 22), (66, true, 20), (67, true, 34), (69, true, 2), (71, true, 42), (72, true, 20), (73, true, 10), (74, true, 10), (75, true, 10), (77, true, 44), (78, true, 20), (79, true, 8), (80, true, 16), (81, true, 4), (82, true, 10), (83, true, 8), (84, true, 8), (85, true, 8), (87, true, 34), (91, true, 34), (93, true, 34), (94, true, 8), (95, true, 8), (96, true, 8), (97, true, 6), (98, true, 2), (99, true, 8), (100, true, 10), (101, true, 7), (102, true, 8), (103, true, 42), (104, true, 42), (105, true, 42), (106, true, 34), (107, true, 8), (108, false, 8), (109, false, 8), (110, false, 8), (111, false, 8), (112, true, 34), (113, false, 188), (114, true, 34)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R255J149t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t4_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 4 ++ [⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 4 ++ [⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t4_sparse1)
    (cert := [(0, true, 1), (1, true, 1), (2, true, 1), (3, true, 1), (4, true, 1), (7, true, 1), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (16, true, 3), (32, true, 1), (33, true, 3), (34, true, 2), (39, true, 1), (41, true, 15), (50, true, 4), (60, true, 2), (61, true, 2), (62, true, 2), (63, true, 2), (64, true, 1), (65, true, 1), (68, true, 4), (69, true, 1), (70, true, 1), (71, true, 2), (76, true, 3), (77, true, 1), (86, true, 4), (88, true, 1), (89, true, 1), (90, true, 1), (91, true, 1), (92, true, 4), (101, true, 2), (103, true, 1), (104, true, 1), (105, true, 1), (106, true, 1), (108, false, 2), (112, true, 1), (114, false, 15)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R255J149t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
