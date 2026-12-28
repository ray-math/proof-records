import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse222

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf444 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse222)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 12), (6, true, 12), (9, true, 12), (11, true, 12), (12, true, 12), (13, true, 10), (14, true, 6), (15, true, 12), (16, true, 4), (17, true, 10), (18, true, 12), (19, true, 2), (20, true, 12), (21, true, 8), (23, true, 12), (24, true, 10), (25, true, 10), (26, true, 6), (27, true, 12), (28, true, 4), (29, true, 2), (30, true, 12), (31, true, 8), (32, true, 10), (33, true, 12), (34, true, 12), (35, true, 12), (36, true, 12), (37, true, 12), (38, true, 12), (39, true, 22), (40, true, 12), (41, true, 10), (42, true, 326), (45, true, 22), (47, true, 22), (50, true, 22), (52, true, 12), (53, true, 10), (55, true, 44), (57, true, 44), (59, true, 22), (62, true, 44), (63, true, 12), (64, true, 10), (66, true, 2), (67, true, 20), (69, true, 22), (71, true, 22), (73, true, 22), (74, true, 11), (75, true, 10), (76, true, 12), (77, true, 12), (78, true, 12), (79, true, 12), (81, false, 10), (84, true, 82), (88, false, 326)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse222_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf445 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse222)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (4, true, 2), (5, true, 12), (7, true, 10), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (15, true, 2), (18, true, 2), (21, true, 2), (22, true, 2), (25, true, 20), (26, true, 2), (29, true, 2), (30, true, 12), (32, true, 2), (34, true, 2), (35, true, 2), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 22), (41, true, 2), (43, true, 12), (44, true, 2), (46, true, 2), (48, true, 10), (49, true, 2), (51, true, 2), (54, true, 4), (56, true, 4), (58, true, 2), (60, true, 2), (61, true, 2), (63, true, 2), (65, true, 2), (68, true, 2), (70, true, 2), (72, true, 2), (74, true, 1), (75, true, 22), (76, true, 2), (77, true, 2), (78, true, 2), (79, true, 2), (81, false, 20), (84, true, 32), (85, false, 10), (86, true, 12), (88, true, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse222_subset r hr


end ProofLab.Erdos1011N41
