import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse90

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf180 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse90)
    (cert := [(0, true, 48), (1, true, 48), (2, true, 48), (3, true, 48), (4, true, 48), (5, true, 48), (7, true, 48), (8, true, 48), (9, true, 48), (10, true, 48), (11, true, 48), (12, true, 30), (13, true, 30), (14, true, 48), (16, true, 48), (18, true, 48), (20, true, 18), (21, true, 12), (22, true, 30), (23, true, 30), (24, true, 30), (26, true, 48), (27, true, 6), (28, true, 18), (29, true, 6), (30, true, 708), (31, true, 276), (32, true, 756), (33, true, 324), (36, true, 30), (37, true, 48), (39, true, 48), (40, true, 48), (42, true, 160), (45, true, 30), (46, true, 30), (47, true, 30), (48, true, 30), (49, true, 78), (50, true, 48), (51, true, 48), (53, true, 48), (54, true, 208), (55, true, 48), (56, true, 208), (57, true, 48), (58, true, 160), (59, true, 30), (60, true, 30), (61, true, 30), (62, true, 30), (63, true, 78), (64, true, 96), (67, true, 30), (69, true, 96), (70, true, 16), (72, true, 32), (73, true, 64), (75, true, 32), (76, true, 48), (77, true, 30), (78, true, 30), (79, true, 78), (80, true, 30), (81, true, 12), (82, true, 18), (83, true, 78), (84, true, 30), (85, true, 78), (86, true, 78), (87, true, 15), (88, true, 9), (89, true, 276), (90, true, 756), (91, true, 48), (92, true, 48), (93, true, 48), (94, false, 708), (99, false, 276), (101, true, 1080), (103, false, 160), (104, true, 672)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse90_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf181 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse90)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 4), (3, true, 4), (4, true, 4), (5, true, 4), (6, true, 4), (7, true, 4), (8, true, 24), (9, true, 4), (10, true, 4), (12, true, 2), (13, true, 2), (15, true, 4), (17, true, 4), (19, true, 4), (20, true, 2), (22, true, 2), (23, true, 2), (25, true, 2), (26, true, 4), (29, true, 2), (30, true, 48), (31, true, 20), (32, true, 52), (33, true, 64), (34, true, 20), (35, true, 20), (36, true, 2), (37, true, 4), (38, true, 4), (41, true, 4), (43, true, 4), (44, true, 12), (45, true, 2), (46, true, 2), (47, true, 2), (48, true, 2), (49, true, 6), (50, true, 4), (52, true, 4), (53, true, 4), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 2), (63, true, 6), (65, true, 4), (66, true, 4), (67, true, 2), (68, true, 8), (71, true, 4), (74, true, 4), (75, true, 4), (76, true, 4), (77, true, 2), (78, true, 2), (79, true, 6), (80, true, 2), (82, true, 2), (83, true, 6), (84, true, 2), (85, true, 6), (86, true, 6), (87, true, 1), (88, true, 1), (89, true, 20), (90, true, 52), (91, true, 4), (92, true, 4), (93, true, 4), (94, false, 48), (99, false, 20), (101, true, 116), (102, false, 20), (103, true, 16), (104, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse90_subset r hr


end ProofLab.Erdos1011N41
