import ProofLab.Erdos1011N41S10A5L7R471J149T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R471J149t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 471 149 2 ++ [⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 471 149 2 ++ [⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R471J149t2_sparse2)
    (cert := [(0, true, 9), (1, true, 9), (2, true, 18), (4, true, 9), (5, true, 9), (6, true, 9), (7, true, 18), (10, true, 9), (13, true, 18), (15, true, 36), (16, true, 54), (24, true, 8), (25, true, 46), (33, true, 18), (34, true, 18), (35, true, 18), (43, true, 36), (44, true, 8), (45, true, 8), (46, true, 38), (47, true, 18), (48, true, 54), (51, true, 62), (53, true, 46), (54, true, 18), (56, true, 18), (57, true, 36), (61, true, 18), (62, true, 18), (63, true, 18), (66, true, 18), (67, true, 18), (68, true, 18), (69, true, 18), (70, true, 18), (71, true, 18), (80, true, 54), (82, true, 34), (83, true, 20), (84, true, 62), (86, true, 24), (87, true, 16), (88, true, 6), (89, true, 44), (91, true, 62), (94, true, 36), (104, true, 27), (107, true, 18), (108, true, 18), (109, true, 18), (111, false, 18), (114, false, 18), (115, true, 36), (117, true, 54)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R471J149t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R471J149t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 471 149 2 ++ [⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 471 149 2 ++ [⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R471J149t2_sparse2)
    (cert := [(0, true, 24), (3, true, 17), (8, true, 3), (9, true, 24), (11, true, 17), (12, true, 10), (13, true, 17), (14, true, 4), (15, true, 17), (17, true, 34), (18, true, 7), (19, true, 7), (20, true, 7), (21, true, 7), (22, true, 3), (23, true, 4), (25, true, 34), (26, true, 7), (27, true, 2), (28, true, 5), (29, true, 3), (30, true, 4), (31, true, 3), (32, true, 4), (34, true, 1), (35, true, 6), (36, true, 7), (37, true, 7), (38, true, 7), (39, true, 7), (40, true, 7), (41, true, 7), (42, true, 7), (43, true, 51), (45, true, 34), (47, true, 34), (49, true, 34), (50, true, 28), (51, true, 37), (52, true, 3), (54, true, 164), (55, true, 7), (57, true, 34), (58, true, 7), (59, true, 7), (60, true, 7), (61, true, 17), (62, true, 17), (64, true, 17), (65, true, 17), (66, true, 34), (69, true, 17), (70, true, 17), (72, true, 7), (73, true, 7), (74, true, 7), (75, true, 7), (76, true, 7), (77, true, 7), (78, true, 7), (79, true, 7), (81, true, 34), (82, true, 34), (84, true, 3), (85, true, 37), (86, true, 3), (88, true, 25), (89, true, 13), (90, true, 9), (91, true, 20), (92, true, 3), (93, true, 3), (94, true, 12), (95, true, 7), (96, true, 7), (97, true, 7), (98, true, 7), (99, true, 7), (100, true, 7), (101, true, 7), (102, true, 7), (103, true, 7), (104, true, 17), (105, true, 24), (106, true, 24), (107, true, 24), (108, true, 24), (109, true, 17), (110, true, 7), (111, false, 34), (114, false, 164), (115, true, 51), (116, true, 34)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R471J149t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
