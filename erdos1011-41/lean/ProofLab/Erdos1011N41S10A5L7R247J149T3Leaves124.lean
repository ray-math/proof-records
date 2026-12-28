import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse124

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf248 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse124)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 2), (10, true, 5), (11, true, 2), (12, true, 5), (13, true, 5), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 4), (19, true, 8), (20, true, 10), (21, true, 5), (22, true, 10), (23, true, 50), (26, true, 10), (27, true, 5), (28, true, 2), (30, true, 5), (31, true, 10), (32, true, 10), (33, true, 2), (35, true, 2), (36, true, 2), (39, true, 2), (40, true, 12), (42, true, 5), (43, true, 2), (45, true, 2), (46, true, 10), (47, true, 5), (48, true, 2), (51, true, 2), (52, true, 12), (54, true, 5), (55, true, 10), (56, true, 5), (57, true, 5), (58, true, 10), (59, true, 5), (60, true, 2), (63, true, 2), (64, true, 12), (66, true, 2), (67, true, 6), (68, true, 6), (69, true, 2), (70, true, 12), (74, true, 8), (75, true, 4), (76, true, 2), (77, true, 3), (78, true, 8), (79, true, 10), (80, true, 10), (81, true, 10), (82, true, 10), (84, true, 25), (87, true, 5), (88, false, 50), (89, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse124_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf249 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse124)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 2), (10, true, 5), (11, true, 2), (12, true, 5), (13, true, 5), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 4), (19, true, 8), (20, true, 10), (21, true, 5), (22, true, 10), (24, true, 10), (25, true, 50), (27, true, 5), (29, true, 2), (30, true, 5), (31, true, 10), (32, true, 10), (34, true, 2), (35, true, 2), (37, true, 2), (38, true, 2), (41, true, 12), (42, true, 5), (44, true, 2), (45, true, 2), (46, true, 10), (47, true, 5), (49, true, 2), (50, true, 2), (53, true, 12), (54, true, 5), (55, true, 10), (56, true, 5), (57, true, 5), (58, true, 10), (59, true, 5), (61, true, 2), (62, true, 2), (65, true, 12), (66, true, 2), (67, true, 6), (68, true, 6), (69, true, 2), (71, true, 6), (72, true, 6), (73, true, 12), (76, true, 2), (77, true, 3), (78, true, 8), (79, true, 10), (80, true, 10), (81, true, 10), (82, true, 10), (84, true, 25), (87, true, 5), (88, true, 10), (89, false, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse124_subset r hr


end ProofLab.Erdos1011N41
