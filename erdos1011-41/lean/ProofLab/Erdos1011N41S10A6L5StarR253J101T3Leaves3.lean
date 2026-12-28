import ProofLab.Erdos1011N41S10A6L5StarR253J101T3Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t3_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(1006, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1460, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1382, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(1006, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1460, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1382, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t3_sparse3)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 4), (9, true, 5), (10, true, 5), (11, true, 4), (12, true, 4), (13, true, 4), (14, true, 4), (15, true, 2), (16, true, 2), (17, true, 6), (18, true, 8), (20, true, 5), (21, true, 5), (22, true, 5), (23, true, 104), (24, true, 4), (25, true, 10), (27, true, 4), (29, true, 10), (30, true, 20), (31, true, 4), (33, true, 4), (34, true, 4), (35, true, 14), (36, true, 5), (37, true, 4), (39, true, 5), (40, true, 10), (41, true, 5), (42, true, 5), (43, true, 5), (44, true, 10), (45, true, 4), (47, true, 4), (48, true, 4), (49, true, 14), (51, true, 4), (52, true, 4), (53, true, 4), (55, true, 8), (56, true, 6), (57, true, 4), (58, true, 14), (59, true, 6), (60, true, 6), (61, true, 2), (62, true, 14), (63, true, 24), (64, true, 5), (65, true, 5), (66, true, 10), (67, true, 5), (68, true, 5), (69, true, 4), (70, true, 1), (71, true, 6), (72, true, 20), (73, true, 10), (74, true, 10), (75, true, 10), (76, true, 10), (77, false, 104), (78, true, 10), (82, true, 30), (83, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t3_sparse3_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t3_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(1006, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1460, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1382, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(1006, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1460, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1382, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t3_sparse3)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 2), (9, true, 5), (10, true, 5), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (16, true, 2), (18, true, 8), (19, true, 4), (20, true, 5), (21, true, 5), (22, true, 5), (23, true, 72), (24, true, 2), (26, true, 10), (28, true, 2), (29, true, 10), (30, true, 10), (31, true, 2), (32, true, 2), (34, true, 2), (35, true, 12), (36, true, 5), (38, true, 2), (39, true, 5), (40, true, 10), (41, true, 5), (42, true, 5), (43, true, 5), (44, true, 10), (45, true, 2), (46, true, 2), (48, true, 2), (49, true, 12), (50, true, 2), (52, true, 2), (53, true, 2), (54, true, 6), (56, true, 6), (57, true, 2), (58, true, 12), (59, true, 6), (60, true, 6), (62, true, 12), (63, true, 22), (64, true, 5), (65, true, 5), (66, true, 10), (67, true, 5), (68, true, 5), (69, true, 2), (70, true, 3), (71, true, 8), (72, true, 10), (73, true, 10), (74, true, 10), (75, true, 10), (76, true, 10), (77, false, 72), (78, true, 10), (82, true, 20), (83, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t3_sparse3_subset r hr


end ProofLab.Erdos1011N41
