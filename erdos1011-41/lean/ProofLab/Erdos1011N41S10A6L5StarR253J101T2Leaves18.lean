import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse18

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t2_leaf36 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t2_sparse18)
    (cert := [(0, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 10), (21, true, 10), (23, true, 10), (25, true, 10), (27, true, 10), (30, true, 10), (32, true, 80), (34, true, 10), (35, true, 10), (36, true, 100), (38, true, 10), (39, true, 10), (42, true, 2), (43, true, 2), (44, true, 2), (45, true, 2), (46, true, 2), (47, true, 12), (48, true, 2), (51, true, 10), (53, true, 10), (54, true, 10), (55, true, 10), (56, true, 10), (59, true, 10), (60, true, 10), (62, true, 10), (63, true, 20), (65, true, 10), (67, true, 20), (73, true, 10), (76, true, 10), (77, true, 5), (78, true, 10), (79, true, 10), (80, true, 10), (82, true, 10), (86, false, 80), (87, true, 10), (88, false, 100)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse18_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t2_leaf37 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t2_sparse18)
    (cert := [(1, true, 6), (2, true, 6), (5, true, 6), (6, true, 12), (8, true, 6), (12, true, 12), (13, true, 6), (15, true, 6), (18, true, 4), (19, true, 14), (20, true, 18), (22, true, 6), (23, true, 6), (24, true, 6), (25, true, 14), (26, true, 4), (27, true, 18), (28, true, 66), (29, true, 66), (31, true, 6), (32, true, 120), (33, true, 6), (34, true, 6), (35, true, 18), (37, true, 18), (40, true, 14), (41, true, 4), (43, true, 4), (44, true, 14), (45, true, 18), (49, true, 6), (50, true, 12), (52, true, 36), (55, true, 18), (57, true, 6), (58, true, 12), (59, true, 18), (60, true, 6), (61, true, 12), (62, true, 18), (63, true, 36), (64, true, 4), (65, true, 14), (66, true, 26), (68, true, 10), (69, true, 8), (70, true, 6), (71, true, 14), (72, true, 6), (74, true, 12), (75, true, 6), (77, true, 9), (78, true, 6), (79, true, 6), (80, true, 6), (81, true, 6), (82, true, 6), (83, false, 6), (84, true, 66), (86, false, 120), (87, true, 12), (89, false, 84)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse18_subset r hr


end ProofLab.Erdos1011N41
