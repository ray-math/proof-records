import ProofLab.Erdos1011N41S10A5L5R253J101T4Sparse11

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t4_leaf22 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t4_sparse11)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 4), (10, true, 5), (11, true, 5), (12, true, 4), (13, true, 4), (14, true, 4), (15, true, 2), (16, true, 2), (17, true, 4), (18, true, 10), (19, true, 2), (20, true, 2), (21, true, 5), (22, true, 70), (23, true, 5), (24, true, 5), (25, true, 4), (26, true, 4), (27, true, 4), (28, true, 4), (30, true, 4), (31, true, 14), (32, true, 5), (33, true, 4), (34, true, 5), (35, true, 10), (36, true, 5), (37, true, 5), (38, true, 10), (39, true, 5), (40, true, 4), (41, true, 4), (44, true, 4), (46, true, 14), (47, true, 4), (48, true, 4), (49, true, 4), (50, true, 14), (51, true, 4), (53, true, 14), (54, true, 14), (57, true, 2), (58, true, 2), (59, true, 10), (60, true, 5), (61, true, 5), (62, true, 5), (63, true, 5), (64, true, 4), (65, true, 1), (66, true, 10), (67, true, 10), (68, true, 10), (69, true, 6), (70, false, 70), (71, true, 10), (72, true, 10), (74, true, 10), (75, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t4_sparse11_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t4_leaf23 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t4_sparse11)
    (cert := [(0, true, 30), (1, true, 30), (2, true, 30), (3, true, 30), (4, true, 30), (5, true, 30), (6, true, 30), (7, true, 30), (8, true, 30), (9, true, 8), (10, true, 15), (11, true, 15), (12, true, 8), (13, true, 8), (14, true, 8), (16, true, 8), (17, true, 8), (18, true, 28), (20, true, 10), (21, true, 15), (22, true, 170), (23, true, 15), (24, true, 15), (25, true, 8), (26, true, 8), (27, true, 8), (29, true, 8), (30, true, 8), (31, true, 38), (32, true, 15), (33, true, 8), (34, true, 15), (35, true, 30), (36, true, 15), (37, true, 15), (38, true, 30), (39, true, 15), (40, true, 8), (42, true, 8), (43, true, 2), (45, true, 6), (46, true, 38), (47, true, 8), (48, true, 8), (49, true, 8), (50, true, 38), (51, true, 4), (52, true, 4), (53, true, 38), (55, true, 14), (56, true, 24), (57, true, 22), (58, true, 10), (59, true, 6), (60, true, 15), (61, true, 15), (62, true, 15), (63, true, 15), (64, true, 8), (65, true, 7), (66, true, 30), (67, true, 30), (68, true, 30), (69, true, 22), (70, false, 170), (71, true, 30), (72, true, 30), (74, true, 30), (75, true, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t4_sparse11_subset r hr


end ProofLab.Erdos1011N41
