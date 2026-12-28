import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse15

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t2_leaf30 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t2_sparse15)
    (cert := [(0, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (19, true, 10), (23, true, 10), (25, true, 10), (27, true, 10), (29, true, 10), (30, true, 10), (31, true, 90), (32, true, 10), (33, true, 10), (34, true, 90), (37, true, 10), (38, true, 6), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 12), (43, true, 2), (44, true, 2), (45, true, 6), (48, true, 10), (49, true, 10), (51, true, 10), (52, true, 10), (53, true, 10), (57, true, 10), (58, true, 10), (60, true, 10), (61, true, 20), (63, true, 10), (65, true, 20), (67, true, 10), (69, true, 10), (70, true, 5), (71, true, 10), (72, true, 10), (74, true, 10), (75, true, 10), (79, false, 90), (81, true, 10), (84, false, 90)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse15_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t2_leaf31 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t2_sparse15)
    (cert := [(0, true, 20), (1, true, 20), (2, true, 20), (5, true, 20), (6, true, 20), (7, true, 20), (9, true, 20), (10, true, 20), (11, true, 20), (13, true, 30), (15, true, 20), (16, true, 20), (18, true, 28), (19, true, 16), (20, true, 6), (21, true, 20), (22, true, 12), (23, true, 18), (24, true, 20), (25, true, 10), (26, true, 20), (27, true, 50), (28, true, 50), (30, true, 60), (31, true, 350), (32, true, 20), (33, true, 50), (35, true, 280), (36, true, 290), (38, true, 22), (39, true, 28), (41, true, 8), (44, true, 108), (46, true, 2), (47, true, 20), (48, true, 28), (50, true, 100), (52, true, 50), (54, true, 20), (55, true, 10), (56, true, 20), (57, true, 50), (58, true, 20), (59, true, 30), (60, true, 50), (61, true, 100), (62, true, 20), (63, true, 30), (64, true, 100), (66, true, 50), (68, true, 50), (70, true, 25), (71, true, 20), (72, true, 20), (73, true, 20), (74, true, 20), (75, true, 20), (79, false, 350), (81, true, 20), (82, true, 10), (84, true, 280), (85, false, 340)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse15_subset r hr


end ProofLab.Erdos1011N41
