import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse30

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf60 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩, ⟨[(745, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩, ⟨[(745, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse30)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (20, true, 2), (22, true, 2), (23, true, 2), (28, true, 2), (32, true, 2), (33, true, 12), (34, true, 10), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 8), (46, true, 2), (48, true, 2), (49, true, 2), (51, true, 2), (52, true, 10), (53, true, 2), (54, true, 10), (55, true, 2), (56, true, 8), (62, true, 2), (64, true, 2), (65, true, 2), (67, true, 2), (69, true, 2), (70, true, 2), (71, true, 4), (72, true, 2), (75, true, 2), (82, true, 2), (84, true, 2), (86, true, 2), (88, true, 1), (91, true, 2), (92, true, 12), (93, true, 2), (99, true, 14), (101, false, 8), (102, true, 32), (104, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse30_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf61 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩, ⟨[(745, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩, ⟨[(745, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse30)
    (cert := [(0, true, 52), (1, true, 52), (2, true, 52), (3, true, 40), (4, true, 52), (5, true, 52), (6, true, 38), (7, true, 52), (8, true, 26), (10, true, 52), (11, true, 52), (13, true, 26), (14, true, 52), (15, true, 52), (16, true, 52), (17, true, 6), (18, true, 4), (19, true, 2), (20, true, 26), (21, true, 26), (23, true, 26), (24, true, 6), (25, true, 6), (26, true, 6), (27, true, 6), (29, true, 40), (30, true, 18), (31, true, 454), (32, true, 52), (35, true, 506), (36, true, 52), (37, true, 6), (38, true, 26), (39, true, 26), (40, true, 26), (41, true, 78), (42, true, 6), (43, true, 6), (44, true, 6), (45, true, 6), (47, true, 58), (48, true, 26), (50, true, 26), (51, true, 26), (52, true, 130), (53, true, 52), (54, true, 130), (55, true, 52), (56, true, 104), (57, true, 26), (58, true, 6), (59, true, 6), (60, true, 6), (61, true, 6), (63, true, 58), (65, true, 78), (66, true, 6), (67, true, 52), (68, true, 26), (71, true, 78), (73, true, 6), (74, true, 6), (76, true, 58), (77, true, 6), (78, true, 6), (79, true, 46), (80, true, 8), (81, true, 4), (83, true, 6), (85, true, 58), (87, true, 58), (89, true, 3), (90, true, 23), (91, true, 506), (92, true, 52), (93, true, 52), (94, false, 454), (99, true, 52), (101, false, 78), (102, true, 494), (104, true, 558)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse30_subset r hr


end ProofLab.Erdos1011N41
