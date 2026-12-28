import ProofLab.Erdos1011N41S10A5L7R501J149T3Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R501J149t3_sparse2)
    (cert := [(0, true, 90), (4, true, 45), (5, true, 117), (6, true, 9), (7, true, 117), (8, true, 63), (10, true, 135), (12, true, 117), (13, true, 27), (14, true, 117), (16, true, 117), (18, true, 117), (19, true, 234), (20, true, 117), (21, true, 117), (22, true, 18), (24, true, 18), (25, true, 18), (26, true, 18), (27, true, 9), (28, true, 9), (29, true, 234), (30, true, 18), (31, true, 18), (32, true, 18), (33, true, 18), (34, true, 18), (35, true, 18), (36, true, 18), (37, true, 18), (38, true, 18), (39, true, 18), (40, true, 18), (41, true, 18), (42, true, 117), (43, true, 117), (46, true, 86), (47, true, 111), (48, true, 37), (50, true, 234), (51, true, 37), (52, true, 185), (53, true, 37), (54, true, 209), (56, true, 1062), (58, true, 234), (59, true, 18), (61, true, 234), (63, true, 468), (64, true, 18), (65, true, 18), (66, true, 18), (73, true, 117), (74, true, 117), (75, true, 18), (76, true, 18), (77, true, 18), (78, true, 18), (79, true, 18), (80, true, 18), (81, true, 18), (82, true, 18), (83, true, 234), (85, true, 62), (86, true, 172), (87, true, 37), (88, true, 160), (89, true, 271), (92, true, 136), (93, true, 271), (94, true, 99), (95, true, 18), (96, true, 117), (97, true, 117), (98, true, 18), (99, true, 18), (100, true, 18), (101, true, 18), (102, true, 18), (103, true, 18), (104, true, 18), (105, true, 18), (106, true, 117), (108, true, 9), (109, true, 72), (110, true, 135), (111, true, 108), (113, true, 18), (114, true, 117), (116, true, 117), (119, false, 1062)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R501J149t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R501J149t3_sparse2)
    (cert := [(0, true, 2), (1, true, 1), (2, true, 2), (3, true, 2), (7, true, 1), (9, true, 1), (11, true, 2), (12, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (19, true, 1), (20, true, 1), (23, true, 2), (29, true, 1), (42, true, 2), (43, true, 2), (44, true, 8), (45, true, 2), (47, true, 1), (49, true, 1), (52, true, 1), (55, true, 2), (57, true, 1), (60, true, 1), (62, true, 1), (63, true, 2), (67, true, 2), (68, true, 2), (69, true, 2), (70, true, 2), (71, true, 2), (72, true, 2), (73, true, 4), (84, true, 1), (86, true, 1), (90, true, 2), (91, true, 1), (107, true, 1), (108, true, 2), (110, true, 2), (112, true, 1), (114, true, 2), (116, true, 2), (120, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R501J149t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
