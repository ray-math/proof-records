import ProofLab.Erdos1011N41S10A5L5R253J101T4Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t4_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t4_sparse2)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (3, true, 6), (4, true, 6), (5, true, 6), (6, true, 6), (7, true, 5), (8, true, 3), (9, true, 3), (10, true, 5), (11, true, 5), (12, true, 5), (13, true, 5), (16, true, 5), (17, true, 11), (18, true, 3), (19, true, 20), (20, true, 3), (21, true, 3), (22, true, 5), (23, true, 5), (24, true, 5), (25, true, 4), (26, true, 1), (27, true, 1), (28, true, 4), (29, true, 11), (30, true, 3), (31, true, 5), (32, true, 3), (33, true, 3), (34, true, 3), (35, true, 3), (36, true, 3), (37, true, 3), (38, true, 6), (39, true, 5), (40, true, 5), (43, true, 4), (44, true, 1), (45, true, 11), (46, true, 5), (47, true, 5), (49, true, 1), (50, true, 2), (51, true, 2), (52, true, 11), (53, true, 5), (54, true, 11), (55, true, 11), (60, true, 5), (61, true, 6), (63, true, 3), (64, true, 6), (65, true, 3), (66, true, 2), (67, true, 1), (69, true, 6), (70, true, 6), (71, true, 1), (72, true, 6), (73, true, 6), (74, false, 20), (77, true, 6), (79, true, 6), (80, false, 68), (81, true, 6), (82, false, 19)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t4_sparse2_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t4_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t4_sparse2)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 10), (8, true, 11), (9, true, 11), (10, true, 10), (11, true, 10), (12, true, 10), (14, true, 4), (15, true, 6), (16, true, 10), (17, true, 32), (18, true, 11), (19, true, 40), (20, true, 11), (21, true, 11), (22, true, 10), (23, true, 10), (24, true, 10), (26, true, 10), (28, true, 10), (29, true, 32), (30, true, 11), (31, true, 10), (32, true, 11), (33, true, 11), (34, true, 11), (35, true, 11), (36, true, 11), (37, true, 11), (38, true, 22), (39, true, 10), (41, true, 10), (42, true, 2), (43, true, 8), (45, true, 32), (46, true, 10), (48, true, 10), (49, true, 10), (52, true, 32), (53, true, 10), (54, true, 32), (56, true, 8), (57, true, 2), (58, true, 22), (59, true, 14), (61, true, 16), (62, true, 2), (63, true, 11), (64, true, 22), (65, true, 11), (67, true, 10), (68, true, 1), (69, true, 22), (70, true, 22), (71, true, 12), (72, true, 22), (73, true, 22), (74, false, 40), (77, true, 22), (79, true, 22), (80, false, 166), (81, true, 22), (82, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t4_sparse2_subset r hr


end ProofLab.Erdos1011N41
