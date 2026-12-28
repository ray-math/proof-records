import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse261

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf522 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], none, some (0 : Int)⟩, ⟨[(948, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], none, some (0 : Int)⟩, ⟨[(948, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse261)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 4), (3, true, 4), (4, true, 4), (5, true, 4), (6, true, 4), (7, true, 4), (8, true, 2), (11, true, 4), (12, true, 2), (13, true, 4), (15, true, 2), (16, true, 4), (17, true, 2), (24, true, 2), (25, true, 4), (26, true, 4), (27, true, 2), (28, true, 2), (30, true, 90), (34, true, 6), (36, true, 6), (38, true, 6), (43, true, 6), (44, true, 2), (45, true, 4), (46, true, 4), (47, true, 2), (48, true, 2), (49, true, 4), (52, true, 2), (53, true, 6), (54, true, 4), (55, true, 4), (56, true, 4), (57, true, 4), (58, true, 4), (59, true, 4), (61, true, 4), (62, true, 2), (65, true, 12), (70, true, 12), (71, true, 6), (74, true, 12), (75, true, 6), (79, true, 6), (83, true, 6), (85, true, 4), (86, true, 2), (88, true, 6), (89, true, 3), (91, true, 4), (92, true, 4), (93, true, 4), (94, true, 2), (95, true, 4), (98, false, 2), (102, true, 24), (103, true, 8), (104, true, 6), (107, false, 90)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse261_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf523 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], none, some (0 : Int)⟩, ⟨[(948, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], none, some (0 : Int)⟩, ⟨[(948, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse261)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (7, true, 2), (9, true, 2), (10, true, 2), (11, true, 1), (14, true, 1), (16, true, 1), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (26, true, 2), (28, true, 38), (29, true, 2), (31, true, 18), (32, true, 16), (33, true, 1), (35, true, 1), (37, true, 1), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 4), (45, true, 1), (47, true, 1), (49, true, 1), (50, true, 2), (51, true, 2), (52, true, 2), (53, true, 40), (54, true, 2), (55, true, 18), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 2), (60, true, 2), (62, true, 4), (63, true, 2), (64, true, 1), (66, true, 2), (67, true, 1), (68, true, 1), (69, true, 1), (72, true, 1), (73, true, 2), (76, true, 2), (77, true, 2), (78, true, 4), (80, true, 2), (81, true, 2), (82, true, 4), (84, true, 2), (85, true, 4), (87, true, 4), (90, true, 1), (91, true, 2), (92, true, 2), (93, true, 2), (94, true, 38), (95, true, 2), (98, false, 38), (101, false, 2), (102, true, 26), (103, true, 42), (104, true, 2), (106, false, 16), (107, true, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse261_subset r hr


end ProofLab.Erdos1011N41
