import ProofLab.Erdos1011N41S10A6L7EdgeR191J149T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R191J149t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 3 ++ [⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(902, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 3 ++ [⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(902, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse1)
    (cert := [(0, true, 72), (1, true, 9), (2, true, 36), (3, true, 1917), (4, true, 153), (5, true, 1827), (6, true, 1980), (7, true, 1881), (8, true, 1989), (9, true, 1980), (10, true, 1980), (11, true, 1917), (12, true, 1980), (13, true, 1800), (14, true, 1980), (15, true, 1980), (16, true, 9), (17, true, 9), (18, true, 9), (19, true, 9), (20, true, 9), (21, true, 9), (22, true, 9), (23, true, 9), (24, true, 9), (25, true, 1980), (26, true, 1969), (27, true, 11), (28, true, 180), (29, true, 9), (30, true, 9), (31, true, 9), (32, true, 9), (33, true, 9), (34, true, 9), (35, true, 9), (36, true, 9), (37, true, 1980), (38, true, 9), (39, true, 1881), (40, true, 9), (41, true, 9), (42, true, 9), (43, true, 11), (44, true, 1969), (45, true, 22), (46, true, 1958), (47, true, 153), (48, true, 27), (49, true, 9), (50, true, 9), (51, true, 9), (52, true, 9), (53, true, 9), (54, true, 9), (55, true, 9), (56, true, 1980), (57, true, 180), (58, true, 1980), (59, true, 1980), (60, true, 180), (61, true, 1980), (62, true, 9), (66, true, 9), (67, true, 9), (68, true, 9), (69, true, 11), (70, true, 1903), (71, true, 1991), (72, true, 55), (73, true, 33), (74, true, 1991), (75, true, 1936), (76, true, 2), (77, true, 1982), (78, true, 180), (79, true, 180), (80, true, 180), (81, true, 180), (82, true, 1287), (83, true, 873), (84, true, 9), (85, true, 9), (86, true, 9), (87, true, 9), (88, true, 9), (89, true, 9), (90, true, 9), (91, true, 9), (92, true, 180), (93, true, 180), (94, true, 1800), (95, true, 360), (96, true, 180), (97, true, 810), (98, true, 1989), (99, true, 1953), (100, true, 1989), (101, true, 72), (102, true, 1980), (103, true, 9), (104, false, 1881), (106, false, 9), (107, false, 180), (109, true, 1980), (110, true, 1980)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R191J149t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 3 ++ [⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(902, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 3 ++ [⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(902, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse1)
    (cert := [(39, true, 1), (63, true, 1), (64, true, 1), (65, true, 1), (104, false, 1), (108, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
