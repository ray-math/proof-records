import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T5Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 5 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 5 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t5_sparse0)
    (cert := [(0, true, 36), (1, true, 36), (4, true, 36), (5, true, 36), (7, true, 36), (8, true, 36), (9, true, 36), (10, true, 36), (13, true, 36), (14, true, 36), (15, true, 54), (16, true, 36), (17, true, 36), (18, true, 30), (20, true, 8), (22, true, 8), (24, true, 8), (26, true, 36), (27, true, 36), (28, true, 18), (29, true, 522), (31, true, 8), (34, true, 8), (36, true, 8), (38, true, 90), (41, true, 2), (42, true, 6), (44, true, 36), (45, true, 26), (46, true, 36), (47, true, 90), (50, true, 8), (51, true, 36), (52, true, 6), (53, true, 36), (54, true, 20), (59, true, 8), (61, true, 28), (62, true, 6), (63, true, 28), (64, true, 36), (68, true, 90), (69, true, 36), (70, true, 18), (71, true, 36), (72, true, 90), (75, true, 36), (76, true, 18), (77, true, 36), (79, true, 180), (85, true, 8), (86, true, 37), (88, true, 36), (89, true, 36), (91, false, 522)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t5_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 5 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 5 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t5_sparse0)
    (cert := [(0, true, 18), (2, true, 42), (3, true, 24), (4, true, 42), (6, true, 42), (11, true, 42), (12, true, 42), (13, true, 42), (14, true, 42), (15, true, 42), (16, true, 42), (17, true, 42), (19, true, 84), (21, true, 84), (23, true, 42), (25, true, 42), (27, true, 18), (30, true, 42), (31, true, 84), (32, true, 14), (33, true, 28), (34, true, 42), (35, true, 336), (37, true, 84), (39, true, 18), (40, true, 14), (42, true, 70), (43, true, 98), (45, true, 14), (46, true, 56), (48, true, 18), (49, true, 28), (50, true, 56), (52, true, 98), (53, true, 70), (55, true, 56), (56, true, 98), (57, true, 14), (58, true, 28), (60, true, 84), (64, true, 168), (65, true, 42), (66, true, 42), (67, true, 18), (69, true, 18), (73, true, 18), (74, true, 12), (77, true, 6), (78, true, 24), (80, true, 12), (81, true, 42), (82, true, 24), (83, true, 9), (84, true, 33), (87, true, 42), (89, true, 42), (91, true, 42), (93, false, 336)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
