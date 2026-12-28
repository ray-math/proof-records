import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse226

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf452 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse226)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 2), (17, true, 2), (19, true, 2), (20, true, 2), (22, true, 4), (24, true, 38), (25, true, 2), (26, true, 2), (27, true, 1), (28, true, 1), (29, true, 1), (31, true, 2), (32, true, 2), (33, true, 2), (34, true, 2), (35, true, 20), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 40), (40, true, 2), (41, true, 4), (43, true, 1), (44, true, 18), (46, true, 1), (47, true, 1), (49, true, 1), (50, true, 20), (51, true, 1), (53, true, 2), (54, true, 2), (55, true, 2), (56, true, 2), (58, true, 4), (59, true, 2), (61, true, 1), (62, true, 2), (63, true, 2), (65, true, 1), (66, true, 1), (67, true, 1), (68, true, 1), (69, true, 2), (70, true, 2), (72, true, 4), (73, true, 2), (74, true, 2), (76, true, 4), (77, true, 2), (78, true, 4), (79, true, 4), (81, true, 1), (83, true, 40), (84, true, 2), (85, true, 2), (86, true, 2), (87, true, 2), (89, false, 38), (92, true, 68), (93, true, 22), (95, true, 2), (96, false, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse226_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf453 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse226)
    (cert := [(0, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (11, true, 2), (12, true, 1), (13, true, 1), (14, true, 1), (16, true, 2), (17, true, 2), (18, true, 2), (21, true, 2), (23, true, 4), (24, true, 38), (25, true, 2), (26, true, 2), (27, true, 1), (28, true, 1), (30, true, 1), (31, true, 2), (32, true, 2), (33, true, 2), (34, true, 2), (35, true, 2), (36, true, 2), (37, true, 22), (38, true, 2), (39, true, 40), (40, true, 2), (41, true, 4), (42, true, 1), (45, true, 2), (46, true, 1), (48, true, 2), (50, true, 22), (51, true, 1), (52, true, 20), (53, true, 2), (54, true, 2), (55, true, 2), (57, true, 2), (58, true, 4), (59, true, 2), (60, true, 1), (62, true, 2), (64, true, 1), (65, true, 2), (66, true, 2), (67, true, 1), (69, true, 2), (71, true, 2), (72, true, 4), (73, true, 2), (75, true, 2), (76, true, 4), (77, true, 2), (78, true, 4), (80, true, 4), (81, true, 1), (82, true, 2), (83, true, 40), (85, true, 2), (86, true, 2), (89, false, 38), (92, true, 70), (93, true, 24), (95, true, 2), (96, true, 2), (97, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse226_subset r hr


end ProofLab.Erdos1011N41
