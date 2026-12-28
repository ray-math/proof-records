import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse21

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t2_leaf42 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t2_sparse21)
    (cert := [(0, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (13, true, 100), (15, true, 10), (16, true, 10), (17, true, 10), (19, true, 10), (21, true, 10), (22, true, 10), (25, true, 10), (28, true, 10), (30, true, 100), (32, true, 170), (35, true, 10), (37, true, 10), (38, true, 90), (39, true, 8), (41, true, 2), (42, true, 2), (43, true, 2), (44, true, 12), (45, true, 2), (46, true, 4), (47, true, 2), (48, true, 10), (51, true, 10), (52, true, 10), (53, true, 10), (55, true, 10), (58, true, 10), (60, true, 10), (62, true, 10), (64, true, 10), (66, true, 20), (68, true, 10), (72, true, 20), (76, true, 10), (79, true, 10), (80, true, 5), (81, true, 10), (82, true, 10), (84, true, 10), (85, true, 10), (89, true, 100), (92, false, 90), (95, true, 10), (97, false, 170)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse21_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t2_leaf43 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t2_sparse21)
    (cert := [(1, true, 3), (2, true, 3), (5, true, 6), (7, true, 3), (8, true, 3), (11, true, 3), (12, true, 3), (14, true, 3), (17, true, 5), (18, true, 1), (19, true, 6), (20, true, 3), (21, true, 3), (22, true, 2), (23, true, 4), (24, true, 2), (25, true, 4), (26, true, 21), (27, true, 18), (29, true, 3), (31, true, 33), (33, true, 3), (34, true, 6), (36, true, 6), (39, true, 5), (40, true, 1), (45, true, 12), (48, true, 3), (49, true, 3), (50, true, 12), (53, true, 3), (54, true, 33), (56, true, 6), (57, true, 6), (59, true, 6), (61, true, 3), (62, true, 3), (63, true, 6), (65, true, 12), (67, true, 1), (69, true, 5), (70, true, 4), (71, true, 3), (72, true, 5), (73, true, 2), (74, true, 3), (75, true, 5), (77, true, 3), (78, true, 3), (80, true, 3), (81, true, 36), (82, true, 3), (83, true, 3), (84, true, 3), (85, true, 3), (86, false, 3), (87, true, 21), (90, false, 33), (95, true, 36), (97, true, 3), (98, false, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse21_subset r hr


end ProofLab.Erdos1011N41
