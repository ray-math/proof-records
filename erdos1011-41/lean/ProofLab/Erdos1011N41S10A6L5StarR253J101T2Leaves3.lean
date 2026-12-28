import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t2_sparse3)
    (cert := [(2, true, 5), (3, true, 5), (5, true, 5), (7, true, 10), (8, true, 5), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (15, true, 120), (17, true, 2), (18, true, 18), (20, true, 10), (21, true, 10), (22, true, 10), (23, true, 10), (24, true, 10), (25, true, 10), (26, true, 16), (27, true, 4), (28, true, 100), (29, true, 20), (30, true, 120), (33, true, 240), (34, true, 20), (36, true, 20), (37, true, 110), (38, true, 10), (41, true, 18), (42, true, 2), (43, true, 8), (44, true, 14), (45, true, 18), (47, true, 16), (48, true, 20), (49, true, 40), (50, true, 10), (51, true, 10), (52, true, 10), (53, true, 20), (54, true, 20), (55, true, 10), (56, true, 10), (57, true, 20), (59, true, 40), (60, true, 20), (61, true, 40), (62, true, 20), (63, true, 20), (65, true, 10), (67, true, 10), (68, true, 10), (69, true, 10), (70, true, 10), (71, true, 10), (72, true, 10), (74, false, 100), (76, true, 120), (79, false, 110), (82, true, 10), (84, true, 10), (86, false, 240)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse3_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t2_sparse3)
    (cert := [(0, true, 5), (1, true, 10), (3, true, 5), (4, true, 5), (5, true, 5), (6, true, 10), (7, true, 10), (8, true, 5), (9, true, 10), (10, true, 10), (11, true, 10), (13, true, 10), (14, true, 10), (16, true, 10), (18, true, 18), (19, true, 2), (20, true, 10), (21, true, 10), (24, true, 10), (25, true, 10), (26, true, 18), (27, true, 2), (28, true, 80), (29, true, 20), (31, true, 10), (32, true, 10), (35, true, 120), (36, true, 20), (38, true, 10), (39, true, 10), (40, true, 2), (42, true, 18), (43, true, 8), (44, true, 16), (45, true, 14), (46, true, 18), (48, true, 20), (49, true, 40), (58, true, 10), (59, true, 10), (60, true, 20), (61, true, 40), (62, true, 20), (64, true, 20), (66, true, 10), (68, true, 10), (69, true, 10), (71, true, 10), (72, true, 5), (74, false, 80), (77, true, 20), (82, true, 10), (83, true, 10), (87, false, 120)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse3_subset r hr


end ProofLab.Erdos1011N41
