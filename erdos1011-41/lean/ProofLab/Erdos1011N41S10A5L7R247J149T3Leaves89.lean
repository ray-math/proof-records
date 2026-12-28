import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse89

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf178 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse89)
    (cert := [(0, true, 10), (1, true, 4), (2, true, 10), (3, true, 10), (4, true, 6), (5, true, 10), (6, true, 10), (7, true, 10), (9, true, 10), (11, true, 10), (12, true, 4), (13, true, 5), (14, true, 4), (16, true, 5), (17, true, 5), (18, true, 4), (20, true, 4), (21, true, 2), (22, true, 2), (24, true, 4), (26, true, 10), (27, true, 4), (28, true, 48), (29, true, 5), (31, true, 42), (32, true, 4), (33, true, 5), (34, true, 10), (35, true, 5), (36, true, 5), (39, true, 5), (40, true, 4), (41, true, 4), (43, true, 4), (44, true, 4), (45, true, 14), (46, true, 5), (48, true, 10), (49, true, 10), (50, true, 4), (51, true, 4), (53, true, 5), (54, true, 10), (55, true, 4), (56, true, 4), (57, true, 14), (58, true, 5), (61, true, 5), (62, true, 10), (63, true, 5), (64, true, 5), (65, true, 5), (66, true, 5), (68, true, 4), (69, true, 4), (70, true, 14), (71, true, 4), (72, true, 2), (73, true, 10), (74, true, 2), (75, true, 4), (76, true, 14), (77, true, 8), (78, true, 6), (80, true, 4), (81, true, 1), (82, true, 6), (83, true, 10), (84, true, 10), (85, true, 10), (86, true, 20), (90, false, 48), (95, false, 42), (97, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse89_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf179 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse89)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 1), (9, true, 2), (10, true, 1), (11, true, 2), (12, true, 2), (13, true, 1), (15, true, 2), (16, true, 1), (17, true, 1), (18, true, 2), (19, true, 2), (22, true, 2), (23, true, 2), (25, true, 2), (26, true, 2), (28, true, 24), (30, true, 1), (31, true, 20), (32, true, 2), (33, true, 1), (34, true, 2), (35, true, 2), (37, true, 6), (38, true, 2), (39, true, 1), (40, true, 2), (42, true, 2), (43, true, 2), (44, true, 2), (45, true, 4), (46, true, 1), (47, true, 4), (50, true, 2), (52, true, 2), (54, true, 3), (55, true, 2), (56, true, 2), (57, true, 4), (59, true, 1), (60, true, 1), (62, true, 2), (63, true, 1), (64, true, 1), (67, true, 2), (68, true, 2), (69, true, 2), (70, true, 4), (71, true, 2), (73, true, 4), (75, true, 2), (76, true, 4), (77, true, 4), (79, true, 1), (83, true, 2), (84, true, 2), (85, true, 2), (86, true, 4), (90, false, 24), (95, false, 20), (96, true, 8), (97, false, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse89_subset r hr


end ProofLab.Erdos1011N41
