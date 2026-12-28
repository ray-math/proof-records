import ProofLab.Erdos1011N41S9A5L7R247J149T4Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R247J149t4_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 4 ++ [⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 4 ++ [⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R247J149t4_sparse2)
    (cert := [(0, true, 9), (1, true, 8), (3, true, 8), (4, true, 6), (5, true, 7), (6, true, 9), (7, true, 1), (9, true, 2), (11, true, 9), (12, true, 9), (13, true, 9), (14, true, 1), (15, true, 1), (17, true, 1), (20, true, 9), (21, true, 9), (31, true, 9), (32, true, 1), (33, true, 82), (36, true, 8), (37, true, 8), (38, true, 3), (40, true, 18), (42, true, 1), (47, true, 8), (48, true, 3), (49, true, 8), (51, true, 2), (52, true, 1), (53, true, 8), (54, true, 3), (55, true, 8), (56, true, 2), (59, true, 18), (62, true, 9), (63, true, 9), (65, true, 9), (66, true, 9), (69, true, 18), (71, true, 36), (79, true, 1), (82, true, 1), (89, true, 1), (90, true, 1), (93, true, 8), (94, true, 1), (97, true, 9), (98, true, 1), (102, true, 9), (103, false, 82)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R247J149t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R247J149t4_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 4 ++ [⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 4 ++ [⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R247J149t4_sparse2)
    (cert := [(0, true, 230), (2, true, 40), (8, true, 192), (9, true, 92), (10, true, 25), (11, true, 190), (14, true, 95), (15, true, 95), (16, true, 15), (17, true, 95), (18, true, 40), (19, true, 15), (21, true, 38), (22, true, 15), (23, true, 15), (24, true, 15), (25, true, 40), (26, true, 98), (27, true, 190), (28, true, 25), (29, true, 40), (30, true, 40), (31, true, 190), (32, true, 95), (34, true, 190), (35, true, 25), (36, true, 120), (37, true, 95), (38, true, 70), (39, true, 40), (41, true, 38), (42, true, 95), (43, true, 40), (44, true, 40), (45, true, 22), (46, true, 18), (47, true, 95), (48, true, 95), (49, true, 95), (50, true, 40), (51, true, 190), (52, true, 95), (53, true, 110), (54, true, 40), (55, true, 135), (56, true, 190), (57, true, 40), (58, true, 40), (60, true, 38), (61, true, 25), (62, true, 63), (64, true, 40), (66, true, 38), (67, true, 30), (68, true, 10), (70, true, 38), (72, true, 152), (73, true, 76), (74, true, 40), (75, true, 40), (76, true, 40), (77, true, 40), (78, true, 40), (80, true, 40), (81, true, 32), (82, true, 8), (83, true, 40), (84, true, 40), (85, true, 25), (86, true, 20), (87, true, 20), (88, true, 40), (91, true, 38), (92, true, 57), (94, true, 230), (95, true, 230), (96, true, 230), (97, true, 230), (98, true, 190), (99, true, 25), (100, true, 15), (101, true, 288), (102, true, 190), (103, true, 190)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R247J149t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
