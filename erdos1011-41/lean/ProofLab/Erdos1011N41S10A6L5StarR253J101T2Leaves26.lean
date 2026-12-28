import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse26

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t2_leaf52 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t2_sparse26)
    (cert := [(0, true, 1), (1, true, 1), (2, true, 1), (5, true, 1), (6, true, 1), (7, true, 1), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 1), (15, true, 1), (17, true, 1), (18, true, 1), (20, true, 1), (21, true, 1), (29, true, 1), (30, true, 1), (31, true, 2), (33, true, 2), (37, true, 3), (39, true, 1), (42, true, 12), (47, true, 1), (48, true, 1), (49, true, 12), (52, true, 1), (53, true, 12), (55, true, 1), (56, true, 1), (57, true, 4), (60, true, 1), (61, true, 1), (63, true, 4), (68, true, 1), (69, true, 1), (73, true, 2), (75, true, 2), (76, true, 1), (78, true, 1), (79, true, 2), (80, true, 4), (81, true, 1), (82, true, 1), (83, true, 4), (85, true, 2), (86, true, 2), (87, true, 1), (90, true, 1), (91, true, 1), (92, true, 1), (93, true, 1), (94, true, 1), (99, true, 1), (102, true, 13), (103, false, 12), (104, true, 1), (105, false, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse26_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t2_leaf53 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t2_sparse26)
    (cert := [(0, true, 10), (3, true, 10), (4, true, 10), (7, true, 14), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (14, true, 10), (16, true, 4), (19, true, 5), (21, true, 5), (22, true, 4), (23, true, 2), (24, true, 2), (25, true, 4), (26, true, 4), (27, true, 4), (28, true, 8), (30, true, 6), (32, true, 5), (34, true, 5), (35, true, 14), (36, true, 10), (37, true, 5), (38, true, 4), (39, true, 26), (40, true, 16), (41, true, 4), (42, true, 104), (43, true, 4), (44, true, 4), (45, true, 4), (46, true, 4), (48, true, 14), (50, true, 5), (51, true, 20), (52, true, 10), (53, true, 30), (54, true, 4), (55, true, 5), (58, true, 15), (59, true, 5), (62, true, 10), (64, true, 5), (65, true, 4), (66, true, 4), (67, true, 4), (69, true, 14), (70, true, 4), (71, true, 4), (72, true, 4), (73, true, 14), (74, true, 4), (75, true, 14), (76, true, 2), (77, true, 10), (78, true, 2), (79, true, 14), (80, true, 24), (81, true, 5), (83, true, 10), (84, true, 5), (88, true, 4), (89, true, 1), (90, true, 22), (91, true, 10), (92, true, 10), (93, true, 10), (94, true, 10), (95, true, 10), (96, false, 4), (97, true, 14), (99, true, 26), (100, false, 16), (102, true, 40), (103, false, 104), (104, true, 10), (106, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse26_subset r hr


end ProofLab.Erdos1011N41
