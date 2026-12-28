import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse11

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t2_leaf22 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse11)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (10, true, 22), (11, true, 22), (12, true, 22), (13, true, 22), (14, true, 22), (15, true, 20), (16, true, 22), (17, true, 22), (18, true, 186), (19, true, 22), (20, true, 2), (21, true, 2), (22, true, 11), (25, true, 11), (27, true, 11), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 24), (34, true, 20), (37, true, 186), (39, true, 22), (41, true, 2), (43, true, 11), (45, true, 164), (46, true, 11), (48, true, 11), (50, true, 2), (51, true, 2), (52, true, 2), (53, true, 2), (54, true, 24), (56, true, 11), (58, true, 11), (60, true, 11), (61, true, 2), (62, true, 2), (63, true, 2), (64, true, 2), (65, true, 10), (66, true, 14), (69, true, 11), (70, true, 11), (71, true, 11), (73, true, 2), (74, true, 11), (75, true, 22), (78, true, 11), (79, true, 11), (80, true, 11), (83, true, 2), (84, true, 2), (85, true, 24), (87, true, 2), (88, true, 2), (89, true, 24), (91, true, 2), (92, true, 18), (93, true, 6), (94, true, 24), (96, true, 46), (99, true, 2), (100, true, 9), (102, true, 22), (103, true, 22), (104, true, 22), (105, true, 22), (107, false, 164), (111, true, 20), (114, true, 186), (115, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse11_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t2_leaf23 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse11)
    (cert := [(3, true, 5), (4, true, 5), (6, true, 5), (7, true, 5), (8, true, 45), (9, true, 5), (10, true, 5), (11, true, 5), (12, true, 5), (13, true, 5), (14, true, 5), (15, true, 5), (16, true, 150), (22, true, 1), (23, true, 9), (24, true, 5), (25, true, 5), (26, true, 5), (27, true, 5), (32, true, 5), (33, true, 5), (34, true, 5), (35, true, 5), (36, true, 65), (38, true, 40), (40, true, 40), (42, true, 1), (44, true, 9), (47, true, 10), (49, true, 10), (55, true, 10), (56, true, 9), (57, true, 1), (59, true, 10), (60, true, 10), (67, true, 10), (68, true, 4), (69, true, 7), (71, true, 9), (72, true, 8), (75, true, 20), (76, true, 5), (77, true, 5), (80, true, 20), (81, true, 5), (82, true, 5), (86, true, 10), (90, true, 10), (92, true, 5), (93, true, 5), (95, true, 10), (97, true, 20), (98, true, 5), (101, true, 5), (102, true, 5), (104, true, 70), (105, true, 5), (111, true, 5), (113, true, 5), (114, false, 65), (115, false, 40), (116, false, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse11_subset r hr


end ProofLab.Erdos1011N41
