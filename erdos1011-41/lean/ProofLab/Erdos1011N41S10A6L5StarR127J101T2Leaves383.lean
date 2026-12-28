import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse383

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf766 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(760, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(760, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse383)
    (cert := [(1, true, 2), (3, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 4), (9, true, 2), (10, true, 2), (12, true, 2), (13, true, 2), (18, true, 2), (19, true, 2), (23, true, 2), (25, true, 2), (26, true, 2), (27, true, 14), (28, true, 20), (29, true, 2), (30, true, 4), (31, true, 4), (32, true, 4), (33, true, 2), (35, true, 2), (38, true, 2), (39, true, 2), (41, true, 12), (44, true, 2), (46, true, 2), (48, true, 2), (49, true, 2), (51, true, 2), (53, true, 2), (54, true, 2), (56, true, 2), (57, true, 2), (59, true, 2), (61, true, 4), (63, true, 2), (65, true, 2), (68, true, 2), (71, true, 2), (73, true, 2), (75, true, 1), (76, true, 2), (77, true, 2), (78, true, 2), (79, true, 2), (80, true, 2), (82, true, 2), (83, true, 14), (84, true, 2), (85, true, 20), (86, true, 2), (87, false, 6), (88, true, 8), (89, false, 2), (92, true, 2), (93, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse383_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf767 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(760, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(760, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse383)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (4, true, 12), (5, true, 12), (8, true, 22), (9, true, 12), (10, true, 12), (11, true, 18), (13, true, 12), (14, true, 12), (15, true, 6), (16, true, 12), (17, true, 12), (18, true, 6), (19, true, 18), (20, true, 12), (21, true, 12), (22, true, 12), (24, true, 6), (27, true, 12), (29, true, 12), (31, true, 16), (32, true, 22), (33, true, 12), (34, true, 18), (35, true, 4), (36, true, 22), (37, true, 4), (38, true, 10), (39, true, 12), (40, true, 12), (42, true, 12), (43, true, 6), (44, true, 12), (45, true, 426), (47, true, 30), (48, true, 30), (50, true, 30), (52, true, 30), (54, true, 12), (55, true, 48), (58, true, 60), (60, true, 30), (62, true, 60), (63, true, 12), (64, true, 18), (66, true, 30), (67, true, 12), (69, true, 6), (70, true, 12), (72, true, 30), (74, true, 30), (75, true, 15), (77, true, 12), (78, true, 12), (79, true, 12), (83, true, 12), (86, true, 12), (87, false, 30), (88, true, 38), (89, false, 10), (92, true, 24), (94, false, 426)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse383_subset r hr


end ProofLab.Erdos1011N41
