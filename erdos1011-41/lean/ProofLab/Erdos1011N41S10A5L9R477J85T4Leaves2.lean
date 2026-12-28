import ProofLab.Erdos1011N41S10A5L9R477J85T4Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R477J85t4_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 4 ++ [⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 4 ++ [⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R477J85t4_sparse2)
    (cert := [(1, true, 2), (2, true, 2), (6, true, 2), (8, true, 2), (10, true, 2), (11, true, 2), (14, true, 2), (16, true, 2), (17, true, 2), (18, true, 1), (21, true, 2), (22, true, 2), (24, true, 1), (26, true, 1), (33, true, 2), (36, true, 1), (38, true, 18), (40, true, 4), (43, true, 2), (44, true, 2), (45, true, 1), (47, true, 1), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 2), (56, true, 4), (57, true, 2), (58, true, 2), (59, true, 4), (60, true, 8), (63, true, 1), (75, true, 1), (78, true, 2), (80, true, 2), (81, true, 1), (86, true, 1), (88, true, 1), (89, true, 2), (90, true, 2), (91, true, 1), (96, true, 1), (98, true, 1), (102, true, 2), (106, true, 2), (108, false, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R477J85t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R477J85t4_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 4 ++ [⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 4 ++ [⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R477J85t4_sparse2)
    (cert := [(0, true, 50), (3, true, 36), (4, true, 2), (5, true, 12), (6, true, 50), (7, true, 38), (9, true, 158), (10, true, 38), (12, true, 50), (13, true, 50), (15, true, 50), (16, true, 38), (19, true, 19), (20, true, 12), (23, true, 12), (24, true, 7), (25, true, 12), (26, true, 50), (27, true, 101), (28, true, 12), (29, true, 108), (30, true, 12), (31, true, 2), (32, true, 10), (33, true, 38), (34, true, 38), (35, true, 12), (37, true, 19), (39, true, 38), (41, true, 12), (42, true, 12), (43, true, 12), (45, true, 19), (46, true, 12), (48, true, 38), (50, true, 19), (53, true, 12), (54, true, 12), (55, true, 12), (61, true, 38), (62, true, 12), (63, true, 19), (64, true, 12), (65, true, 6), (66, true, 6), (67, true, 2), (68, true, 10), (69, true, 12), (70, true, 12), (71, true, 12), (72, true, 12), (73, true, 10), (74, true, 2), (75, true, 19), (76, true, 2), (77, true, 10), (78, true, 26), (79, true, 12), (81, true, 19), (82, true, 2), (83, true, 10), (84, true, 12), (85, true, 12), (87, true, 19), (88, true, 19), (90, true, 45), (91, true, 12), (92, true, 12), (93, true, 2), (94, true, 10), (95, true, 12), (97, true, 19), (99, true, 50), (100, true, 50), (101, true, 50), (102, true, 38), (103, true, 12), (104, false, 108), (105, true, 132), (106, true, 38), (107, true, 38), (108, true, 38)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R477J85t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
