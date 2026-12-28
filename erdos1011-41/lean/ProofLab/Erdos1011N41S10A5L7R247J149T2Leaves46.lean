import ProofLab.Erdos1011N41S10A5L7R247J149T2Sparse46

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t2_leaf92 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t2_sparse46)
    (cert := [(0, true, 5), (2, true, 6), (3, true, 1), (4, true, 6), (5, true, 6), (6, true, 36), (7, true, 6), (8, true, 6), (9, true, 6), (10, true, 6), (12, true, 6), (13, true, 6), (15, true, 6), (16, true, 6), (19, true, 6), (20, true, 1), (21, true, 3), (22, true, 1), (23, true, 6), (25, true, 30), (29, true, 30), (30, true, 6), (31, true, 6), (33, true, 5), (35, true, 54), (38, true, 6), (39, true, 6), (41, true, 6), (42, true, 36), (43, true, 5), (45, true, 6), (46, true, 12), (47, true, 6), (49, true, 6), (50, true, 6), (52, true, 6), (54, true, 6), (56, true, 5), (57, true, 5), (59, true, 5), (60, true, 3), (61, true, 1), (62, true, 1), (63, true, 2), (64, true, 1), (65, true, 6), (67, true, 6), (68, true, 6), (73, true, 48), (75, false, 30), (77, true, 42), (78, false, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse46_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t2_leaf93 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t2_sparse46)
    (cert := [(0, true, 18), (1, true, 18), (2, true, 18), (7, true, 18), (9, true, 18), (10, true, 18), (11, true, 18), (12, true, 18), (13, true, 18), (14, true, 18), (16, true, 18), (17, true, 4), (18, true, 14), (20, true, 18), (23, true, 12), (24, true, 6), (26, true, 18), (27, true, 18), (28, true, 72), (30, true, 18), (31, true, 14), (32, true, 4), (34, true, 18), (36, true, 18), (37, true, 20), (38, true, 2), (39, true, 8), (40, true, 6), (41, true, 18), (44, true, 18), (45, true, 18), (46, true, 36), (47, true, 18), (48, true, 16), (49, true, 2), (50, true, 16), (51, true, 20), (53, true, 2), (54, true, 20), (55, true, 18), (57, true, 18), (58, true, 18), (61, true, 18), (63, true, 9), (65, true, 18), (66, true, 18), (68, true, 18), (77, true, 18), (78, true, 36), (81, false, 72)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse46_subset r hr


end ProofLab.Erdos1011N41
