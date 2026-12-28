import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse18

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf36 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse18)
    (cert := [(0, true, 66), (1, true, 66), (2, true, 66), (3, true, 242), (4, true, 176), (5, true, 66), (6, true, 66), (7, true, 66), (8, true, 66), (9, true, 66), (10, true, 30), (12, true, 12), (13, true, 18), (15, true, 66), (17, true, 66), (18, true, 66), (20, true, 30), (21, true, 6), (23, true, 24), (25, true, 30), (27, true, 6), (28, true, 24), (32, true, 30), (34, true, 66), (35, true, 890), (37, true, 66), (38, true, 242), (39, true, 956), (40, true, 66), (42, true, 30), (44, true, 66), (45, true, 66), (46, true, 66), (47, true, 66), (48, true, 66), (50, true, 30), (51, true, 30), (52, true, 30), (54, true, 30), (56, true, 96), (58, true, 66), (59, true, 66), (61, true, 176), (67, true, 22), (68, true, 44), (70, true, 30), (71, true, 30), (72, true, 24), (73, true, 6), (74, true, 30), (75, true, 96), (77, true, 132), (79, true, 30), (80, true, 66), (81, true, 66), (83, true, 22), (84, true, 44), (87, true, 132), (88, true, 22), (89, true, 44), (90, true, 30), (91, true, 30), (93, true, 96), (94, true, 30), (95, true, 30), (96, true, 96), (97, true, 96), (98, true, 15), (99, true, 18), (102, true, 66), (103, true, 956), (104, true, 66), (105, true, 66), (106, true, 66), (107, false, 96), (108, false, 890), (112, false, 66), (114, true, 308), (115, true, 1022), (116, false, 30), (117, true, 132), (118, false, 176)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse18_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf37 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse18)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 14), (5, true, 14), (6, true, 14), (7, true, 14), (11, true, 12), (14, true, 12), (15, true, 7), (16, true, 7), (19, true, 7), (20, true, 12), (22, true, 4), (23, true, 6), (24, true, 2), (26, true, 12), (27, true, 10), (29, true, 2), (30, true, 14), (31, true, 2), (33, true, 8), (34, true, 2), (35, true, 148), (36, true, 122), (37, true, 14), (39, true, 162), (40, true, 136), (41, true, 12), (43, true, 7), (45, true, 7), (46, true, 7), (47, true, 14), (49, true, 12), (51, true, 12), (53, true, 12), (54, true, 12), (55, true, 26), (57, true, 7), (60, true, 7), (62, true, 7), (63, true, 7), (64, true, 7), (65, true, 7), (66, true, 14), (67, true, 7), (69, true, 12), (71, true, 12), (73, true, 12), (74, true, 12), (75, true, 26), (76, true, 7), (78, true, 14), (79, true, 12), (80, true, 7), (82, true, 14), (85, true, 14), (86, true, 7), (90, true, 12), (91, true, 12), (92, true, 26), (94, true, 12), (95, true, 12), (96, true, 26), (97, true, 26), (100, true, 5), (101, true, 2), (102, true, 136), (103, true, 162), (104, true, 14), (105, true, 14), (107, false, 26), (108, false, 148), (114, true, 14), (115, true, 298), (116, false, 12), (117, true, 14), (118, true, 42), (120, false, 122)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse18_subset r hr


end ProofLab.Erdos1011N41
