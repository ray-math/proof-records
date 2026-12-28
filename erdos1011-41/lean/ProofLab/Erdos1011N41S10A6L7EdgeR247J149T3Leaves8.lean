import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T3Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t3_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(686, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(686, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse8)
    (cert := [(0, true, 10), (2, true, 22), (3, true, 22), (5, true, 10), (7, true, 280), (8, true, 270), (9, true, 32), (11, true, 270), (12, true, 270), (13, true, 280), (14, true, 280), (15, true, 32), (16, true, 10), (17, true, 10), (18, true, 10), (19, true, 6), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 8), (25, true, 22), (28, true, 22), (29, true, 10), (30, true, 32), (31, true, 10), (32, true, 10), (33, true, 10), (34, true, 10), (35, true, 10), (36, true, 10), (37, true, 248), (38, true, 22), (40, true, 418), (41, true, 248), (44, true, 22), (46, true, 10), (47, true, 22), (48, true, 10), (49, true, 248), (51, true, 2), (52, true, 8), (53, true, 10), (54, true, 10), (55, true, 10), (56, true, 32), (57, true, 10), (58, true, 22), (59, true, 280), (60, true, 280), (61, true, 22), (64, true, 22), (66, true, 280), (67, true, 32), (68, true, 22), (72, true, 44), (74, true, 10), (75, true, 12), (76, true, 22), (78, true, 10), (79, true, 54), (81, true, 32), (83, true, 10), (84, true, 22), (86, true, 10), (87, true, 10), (88, true, 10), (89, true, 10), (90, true, 11), (91, true, 32), (92, true, 32), (93, true, 280), (94, true, 280), (95, true, 22), (96, true, 10), (97, false, 248), (100, false, 248), (102, true, 42), (103, true, 560), (104, false, 10), (105, false, 10), (106, false, 248), (107, true, 312), (108, true, 418)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse8_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t3_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(686, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(686, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse8)
    (cert := [(1, true, 18), (3, true, 18), (4, true, 18), (6, true, 18), (7, true, 18), (8, true, 18), (10, true, 18), (11, true, 18), (13, true, 18), (14, true, 18), (24, true, 8), (26, true, 10), (27, true, 4), (28, true, 14), (30, true, 18), (38, true, 18), (39, true, 18), (42, true, 16), (43, true, 2), (45, true, 54), (46, true, 18), (50, true, 18), (56, true, 18), (57, true, 18), (58, true, 18), (59, true, 18), (60, true, 18), (61, true, 12), (62, true, 20), (63, true, 2), (65, true, 2), (69, true, 18), (70, true, 10), (71, true, 6), (72, true, 20), (73, true, 2), (74, true, 20), (77, true, 18), (80, true, 36), (82, true, 18), (85, true, 18), (90, true, 9), (92, true, 18), (93, true, 18), (101, true, 18), (102, true, 36), (103, true, 36), (106, true, 18), (107, false, 54)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse8_subset r hr


end ProofLab.Erdos1011N41
