import ProofLab.Erdos1011N41S10A5L5R253J229T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J229t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 229 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 229 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J229t2_sparse2)
    (cert := [(0, true, 5), (1, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 5), (8, true, 6), (9, true, 10), (12, true, 6), (13, true, 4), (14, true, 3), (15, true, 3), (16, true, 6), (19, true, 6), (23, true, 15), (24, true, 15), (25, true, 15), (26, true, 6), (29, true, 6), (30, true, 6), (32, true, 40), (33, true, 10), (34, true, 6), (35, true, 4), (37, true, 6), (40, true, 6), (41, true, 6), (43, true, 6), (45, true, 2), (46, true, 4), (47, true, 6), (49, true, 10), (53, true, 8), (56, true, 12), (58, true, 10), (59, true, 2), (60, true, 8), (62, true, 12), (63, true, 2), (65, true, 2), (66, true, 2), (67, true, 2), (68, true, 6), (69, true, 6), (70, true, 4), (71, true, 2), (72, true, 6), (74, true, 6), (75, true, 6), (76, true, 6), (79, true, 6), (80, true, 6), (81, true, 6), (83, true, 2), (84, true, 4), (85, true, 2), (86, true, 4), (87, true, 1), (88, true, 4), (89, true, 15), (90, true, 15), (91, true, 15), (92, true, 15), (93, true, 15), (94, true, 9), (95, true, 15), (96, true, 15), (97, true, 15), (98, true, 10), (99, false, 40), (103, true, 45)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J229t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 229 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 229 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J229t2_sparse2)
    (cert := [(0, true, 15), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 5), (8, true, 6), (10, true, 6), (11, true, 4), (12, true, 10), (14, true, 6), (16, true, 3), (17, true, 3), (18, true, 6), (20, true, 15), (21, true, 15), (22, true, 15), (27, true, 6), (28, true, 6), (31, true, 6), (32, true, 40), (33, true, 10), (36, true, 10), (38, true, 6), (39, true, 6), (41, true, 2), (42, true, 4), (43, true, 6), (44, true, 6), (48, true, 6), (50, true, 10), (51, true, 2), (52, true, 12), (54, true, 8), (55, true, 2), (57, true, 10), (60, true, 6), (61, true, 12), (64, true, 2), (65, true, 6), (68, true, 6), (69, true, 6), (70, true, 4), (71, true, 2), (73, true, 6), (74, true, 6), (75, true, 6), (77, true, 6), (78, true, 4), (79, true, 2), (80, true, 6), (81, true, 2), (82, true, 4), (83, true, 6), (85, true, 2), (86, true, 4), (87, true, 1), (88, true, 4), (89, true, 15), (90, true, 15), (91, true, 15), (92, true, 15), (93, true, 15), (94, true, 9), (95, true, 15), (96, true, 15), (97, true, 15), (99, false, 40), (102, true, 45)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_subset r hr


end ProofLab.Erdos1011N41
