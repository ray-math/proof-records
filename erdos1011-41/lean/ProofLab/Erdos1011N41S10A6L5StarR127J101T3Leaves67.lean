import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse67

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf134 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(780, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(780, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse67)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 2), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 10), (8, true, 12), (9, true, 12), (10, true, 12), (11, true, 12), (12, true, 12), (13, true, 12), (14, true, 2), (15, true, 2), (16, true, 12), (17, true, 12), (18, true, 12), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 10), (24, true, 4), (26, true, 102), (27, true, 2), (28, true, 12), (29, true, 12), (30, true, 106), (31, true, 58), (32, true, 94), (33, true, 2), (37, true, 2), (38, true, 2), (39, true, 2), (40, true, 14), (41, true, 12), (42, true, 12), (43, true, 12), (44, true, 106), (45, true, 12), (46, true, 106), (47, true, 12), (48, true, 94), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 2), (53, true, 14), (54, true, 24), (55, true, 2), (56, true, 12), (57, true, 12), (58, true, 12), (59, true, 24), (60, true, 12), (61, true, 2), (62, true, 2), (63, true, 8), (64, true, 6), (65, true, 2), (66, true, 2), (67, true, 14), (68, true, 2), (69, true, 14), (70, true, 14), (71, true, 1), (72, true, 5), (73, true, 10), (74, true, 12), (75, true, 12), (76, true, 12), (83, false, 102), (84, false, 94), (86, true, 330), (87, true, 152)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse67_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf135 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(780, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(780, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse67)
    (cert := [(25, true, 1), (34, true, 1), (35, true, 1), (36, true, 1), (79, false, 1), (85, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse67_subset r hr


end ProofLab.Erdos1011N41
