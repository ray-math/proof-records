import ProofLab.Erdos1011N41S10A5L5R255J101T4Sparse9

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t4_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 4 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 4 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J101t4_sparse9)
    (cert := [(0, true, 5), (1, true, 10), (2, true, 10), (3, true, 5), (4, true, 5), (5, true, 10), (6, true, 10), (7, true, 5), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 20), (18, true, 10), (19, true, 10), (20, true, 10), (22, true, 110), (28, true, 10), (29, true, 30), (32, true, 15), (33, true, 15), (35, true, 11), (36, true, 11), (37, true, 8), (39, true, 15), (40, true, 15), (42, true, 5), (43, true, 5), (44, true, 30), (47, true, 30), (48, true, 30), (50, true, 10), (51, true, 10), (52, true, 10), (53, true, 11), (54, true, 11), (55, true, 8), (57, true, 1), (58, true, 1), (65, true, 15), (66, true, 10), (67, true, 10), (68, true, 10), (70, true, 10), (71, false, 110)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J101t4_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t4_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 4 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 4 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J101t4_sparse9)
    (cert := [(0, true, 15), (1, true, 18), (2, true, 18), (3, true, 15), (4, true, 3), (5, true, 10), (6, true, 18), (7, true, 3), (8, true, 8), (9, true, 12), (10, true, 18), (11, true, 18), (12, true, 6), (13, true, 18), (15, true, 4), (16, true, 4), (17, true, 4), (20, true, 18), (21, true, 4), (23, true, 18), (24, true, 4), (25, true, 4), (26, true, 4), (27, true, 14), (28, true, 18), (30, true, 18), (31, true, 4), (32, true, 14), (33, true, 6), (34, true, 2), (35, true, 14), (36, true, 8), (38, true, 8), (39, true, 14), (41, true, 8), (43, true, 8), (45, true, 18), (46, true, 18), (49, true, 18), (50, true, 18), (53, true, 6), (54, true, 8), (55, true, 8), (56, true, 8), (59, true, 6), (60, true, 2), (61, true, 4), (62, true, 8), (63, true, 4), (64, true, 4), (65, true, 5), (66, true, 18), (67, true, 18), (68, true, 18), (70, true, 32), (71, true, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J101t4_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
