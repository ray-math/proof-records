import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(942, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(942, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse0)
    (cert := [(0, true, 196), (1, true, 196), (3, true, 2136), (4, true, 176), (5, true, 774), (6, true, 196), (7, true, 196), (8, true, 774), (9, true, 196), (10, true, 176), (11, true, 196), (13, true, 196), (14, true, 176), (15, true, 196), (17, true, 194), (18, true, 196), (19, true, 196), (20, true, 774), (21, true, 20), (22, true, 384), (23, true, 6), (24, true, 20), (25, true, 196), (26, true, 194), (27, true, 390), (29, true, 20), (30, true, 20), (31, true, 20), (32, true, 20), (33, true, 136), (34, true, 98), (35, true, 176), (36, true, 5166), (37, true, 390), (38, true, 20), (39, true, 1362), (44, true, 390), (46, true, 390), (47, true, 20), (48, true, 20), (49, true, 20), (50, true, 20), (51, true, 410), (52, true, 390), (53, true, 20), (54, true, 20), (56, true, 572), (57, true, 208), (58, true, 20), (59, true, 20), (60, true, 410), (62, true, 390), (63, true, 2), (64, true, 778), (66, true, 6), (67, true, 384), (69, true, 12), (72, true, 768), (73, true, 578), (74, true, 20), (75, true, 20), (76, true, 410), (77, true, 20), (78, true, 410), (80, true, 20), (81, true, 410), (82, true, 58), (83, true, 156), (84, true, 196), (85, true, 800), (86, true, 20), (87, true, 20), (88, true, 20), (89, true, 20), (90, true, 175), (91, true, 196), (92, true, 196), (93, true, 196), (94, true, 196), (95, true, 196), (96, false, 5166), (97, false, 390), (98, false, 968), (99, false, 1362)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(942, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(942, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse0)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 4), (4, true, 4), (5, true, 35), (7, true, 4), (8, true, 4), (10, true, 4), (12, true, 4), (13, true, 35), (15, true, 4), (16, true, 4), (17, true, 6), (18, true, 4), (19, true, 4), (20, true, 33), (22, true, 10), (25, true, 5), (26, true, 5), (27, true, 4), (28, true, 6), (33, true, 4), (34, true, 2), (35, true, 4), (36, true, 66), (37, true, 10), (40, true, 23), (41, true, 35), (42, true, 35), (43, true, 10), (45, true, 10), (51, true, 10), (52, true, 10), (55, true, 15), (56, true, 5), (60, true, 10), (61, true, 10), (63, true, 20), (65, true, 31), (66, true, 4), (67, true, 4), (68, true, 2), (70, true, 19), (71, true, 1), (76, true, 10), (78, true, 6), (79, true, 4), (81, true, 10), (82, true, 2), (83, true, 4), (84, true, 4), (85, true, 20), (90, true, 5), (91, true, 4), (93, true, 4), (94, true, 4), (95, true, 4), (96, false, 66), (97, false, 41), (98, false, 10), (99, true, 93)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
