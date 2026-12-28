import ProofLab.Erdos1011N41S10A5L5R127J101T5Sparse16

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse16)
    (cert := [(0, true, 40), (1, true, 70), (2, true, 110), (4, true, 110), (5, true, 110), (6, true, 110), (7, true, 110), (8, true, 110), (9, true, 110), (11, true, 60), (12, true, 10), (13, true, 70), (14, true, 70), (15, true, 40), (16, true, 44), (18, true, 66), (20, true, 44), (21, true, 66), (22, true, 10), (23, true, 40), (24, true, 20), (25, true, 30), (26, true, 40), (27, true, 50), (28, true, 20), (29, true, 70), (30, true, 110), (31, true, 660), (32, true, 110), (33, true, 700), (34, true, 70), (36, true, 110), (38, true, 88), (39, true, 22), (41, true, 88), (42, true, 22), (43, true, 70), (44, true, 40), (45, true, 30), (46, true, 70), (47, true, 70), (49, true, 110), (51, true, 110), (54, true, 110), (55, true, 70), (56, true, 70), (57, true, 70), (58, true, 70), (59, true, 220), (61, true, 70), (62, true, 22), (63, true, 132), (64, true, 110), (66, true, 110), (69, true, 22), (70, true, 66), (71, true, 110), (73, true, 22), (74, true, 70), (75, true, 70), (76, true, 70), (77, true, 70), (78, true, 70), (79, true, 15), (80, true, 40), (82, true, 110), (83, true, 110), (84, true, 110), (85, true, 110), (86, true, 110), (87, true, 110), (90, true, 110), (91, true, 110), (92, false, 700), (95, false, 110), (97, false, 660)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse16_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse16)
    (cert := [(3, true, 20), (10, true, 30), (14, true, 20), (15, true, 10), (16, true, 20), (17, true, 10), (19, true, 4), (20, true, 2), (21, true, 24), (35, true, 300), (37, true, 30), (40, true, 30), (42, true, 30), (48, true, 10), (49, true, 20), (50, true, 10), (51, true, 20), (52, true, 2), (53, true, 4), (54, true, 24), (60, true, 60), (64, true, 60), (65, true, 20), (67, true, 50), (68, true, 4), (72, true, 64), (81, true, 15), (95, false, 30), (99, false, 300)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse16_subset r hr


end ProofLab.Erdos1011N41
