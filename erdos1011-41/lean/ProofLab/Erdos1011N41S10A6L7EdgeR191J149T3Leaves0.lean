import ProofLab.Erdos1011N41S10A6L7EdgeR191J149T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R191J149t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 3 ++ [⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(902, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 3 ++ [⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(902, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse0)
    (cert := [(0, true, 54), (2, true, 54), (4, true, 54), (6, true, 54), (7, true, 54), (8, true, 54), (9, true, 54), (10, true, 54), (11, true, 54), (13, true, 54), (15, true, 180), (16, true, 54), (17, true, 36), (18, true, 54), (19, true, 108), (21, true, 56), (22, true, 34), (23, true, 8), (24, true, 82), (25, true, 36), (27, true, 54), (28, true, 1116), (30, true, 108), (31, true, 90), (34, true, 90), (36, true, 90), (37, true, 54), (39, true, 90), (42, true, 90), (44, true, 90), (46, true, 90), (47, true, 54), (48, true, 36), (49, true, 58), (50, true, 20), (51, true, 10), (53, true, 92), (54, true, 84), (55, true, 92), (56, true, 2), (58, true, 2), (59, true, 38), (60, true, 92), (61, true, 36), (64, true, 90), (65, true, 18), (66, true, 54), (67, true, 18), (69, true, 90), (71, true, 90), (74, true, 180), (75, true, 54), (76, true, 36), (78, true, 90), (80, true, 180), (82, true, 45), (86, true, 54), (88, true, 54), (89, true, 54), (90, false, 108), (92, false, 54), (93, false, 90), (95, false, 1116)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R191J149t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 3 ++ [⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(902, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 3 ++ [⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(902, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse0)
    (cert := [(0, true, 4), (1, true, 4), (3, true, 4), (5, true, 4), (6, true, 4), (8, true, 4), (10, true, 4), (11, true, 4), (12, true, 4), (13, true, 4), (14, true, 4), (16, true, 8), (18, true, 4), (19, true, 20), (20, true, 4), (21, true, 4), (23, true, 4), (26, true, 1), (29, true, 4), (32, true, 4), (33, true, 4), (35, true, 1), (37, true, 4), (38, true, 12), (40, true, 1), (41, true, 4), (43, true, 4), (45, true, 1), (48, true, 4), (52, true, 8), (57, true, 4), (58, true, 4), (62, true, 4), (63, true, 1), (65, true, 1), (68, true, 1), (70, true, 1), (72, true, 2), (73, true, 3), (77, true, 1), (79, true, 1), (81, true, 5), (83, true, 1), (84, true, 1), (85, true, 4), (87, true, 4), (89, true, 4), (92, false, 4), (93, false, 1), (95, true, 4), (96, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
