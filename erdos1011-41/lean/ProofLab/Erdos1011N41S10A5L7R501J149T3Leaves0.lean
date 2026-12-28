import ProofLab.Erdos1011N41S10A5L7R501J149T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R501J149t3_sparse0)
    (cert := [(0, true, 55), (1, true, 54), (2, true, 70), (3, true, 55), (4, true, 15), (5, true, 39), (6, true, 70), (7, true, 45), (8, true, 55), (9, true, 25), (10, true, 15), (11, true, 55), (12, true, 15), (14, true, 31), (16, true, 31), (17, true, 15), (18, true, 40), (19, true, 70), (20, true, 15), (21, true, 15), (22, true, 10), (23, true, 5), (24, true, 10), (25, true, 5), (27, true, 31), (28, true, 15), (29, true, 15), (30, true, 5), (31, true, 10), (32, true, 15), (33, true, 5), (34, true, 10), (35, true, 15), (36, true, 15), (37, true, 5), (38, true, 10), (39, true, 15), (40, true, 15), (41, true, 15), (42, true, 920), (43, true, 15), (45, true, 15), (46, true, 125), (48, true, 31), (49, true, 15), (50, true, 31), (52, true, 39), (53, true, 63), (55, true, 39), (56, true, 24), (57, true, 7), (58, true, 31), (60, true, 16), (62, true, 24), (63, true, 46), (64, true, 55), (65, true, 15), (66, true, 125), (67, true, 125), (68, true, 55), (69, true, 55), (70, true, 125), (71, true, 55), (72, true, 55), (73, true, 55), (74, true, 55), (79, true, 235), (86, true, 15), (87, true, 15), (88, true, 15), (90, true, 31), (91, true, 15), (92, true, 24), (93, true, 7), (94, true, 39), (95, true, 70), (97, true, 32), (98, true, 15), (99, true, 15), (100, true, 15), (103, true, 15), (104, true, 15), (105, true, 15), (106, true, 15), (107, true, 15), (109, true, 31), (110, true, 24), (111, true, 55), (112, true, 15), (113, true, 70), (114, true, 55), (115, true, 15), (116, false, 920)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R501J149t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R501J149t3_sparse0)
    (cert := [(1, true, 72), (11, true, 18), (13, true, 18), (15, true, 18), (26, true, 18), (44, true, 126), (47, true, 18), (51, true, 18), (53, true, 18), (54, true, 18), (57, true, 18), (59, true, 18), (61, true, 36), (75, true, 2), (76, true, 2), (77, true, 2), (78, true, 2), (79, true, 2), (80, true, 2), (81, true, 2), (82, true, 2), (83, true, 2), (84, true, 2), (85, true, 2), (89, true, 18), (92, true, 18), (96, true, 36), (101, true, 18), (102, true, 18), (108, true, 9), (117, false, 126)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R501J149t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
