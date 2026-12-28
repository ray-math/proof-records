import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse55

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t2_leaf110 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t2_sparse55)
    (cert := [(0, true, 2), (1, true, 1), (2, true, 2), (4, true, 2), (6, true, 8), (7, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (16, true, 2), (19, true, 2), (20, true, 1), (23, true, 2), (25, true, 6), (29, true, 4), (31, true, 2), (32, true, 2), (33, true, 1), (35, true, 2), (36, true, 1), (41, true, 2), (42, true, 2), (43, true, 2), (46, true, 2), (48, true, 4), (50, true, 2), (51, true, 2), (52, true, 2), (55, true, 1), (57, true, 1), (61, true, 1), (64, true, 1), (65, true, 1), (67, true, 1), (68, true, 1), (69, true, 1), (71, true, 2), (73, true, 4), (75, true, 2), (77, true, 2), (80, true, 1), (81, true, 2), (82, true, 1), (84, true, 2), (85, true, 2), (87, true, 2), (88, true, 2), (89, true, 1), (91, true, 2), (92, true, 2), (93, true, 2), (94, true, 2), (95, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse55_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t2_leaf111 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t2_sparse55)
    (cert := [(0, true, 6), (3, true, 6), (4, true, 6), (5, true, 6), (8, true, 2), (9, true, 12), (10, true, 6), (11, true, 12), (12, true, 12), (13, true, 10), (14, true, 2), (15, true, 8), (16, true, 12), (17, true, 6), (18, true, 4), (19, true, 12), (20, true, 12), (21, true, 10), (22, true, 10), (24, true, 12), (26, true, 10), (27, true, 12), (28, true, 6), (29, true, 4), (30, true, 12), (33, true, 12), (34, true, 2), (37, true, 12), (38, true, 10), (39, true, 2), (40, true, 8), (41, true, 12), (42, true, 12), (43, true, 12), (44, true, 12), (45, true, 324), (47, true, 22), (49, true, 44), (50, true, 22), (53, true, 44), (54, true, 12), (56, true, 10), (58, true, 2), (59, true, 20), (60, true, 12), (62, true, 10), (63, true, 12), (64, true, 10), (66, true, 22), (70, true, 44), (72, true, 22), (74, true, 44), (76, true, 22), (77, true, 12), (78, true, 10), (79, true, 11), (81, true, 12), (82, true, 12), (83, true, 12), (84, true, 10), (85, true, 12), (86, true, 6), (89, true, 14), (92, true, 12), (93, true, 24), (96, false, 324)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse55_subset r hr


end ProofLab.Erdos1011N41
