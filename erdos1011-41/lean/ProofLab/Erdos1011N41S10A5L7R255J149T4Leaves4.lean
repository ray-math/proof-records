import ProofLab.Erdos1011N41S10A5L7R255J149T4Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t4_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 4 ++ [⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 4 ++ [⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t4_sparse4)
    (cert := [(0, true, 88), (2, true, 88), (3, true, 88), (4, true, 88), (5, true, 64), (6, true, 88), (8, true, 52), (9, true, 88), (10, true, 88), (11, true, 88), (12, true, 88), (13, true, 88), (14, true, 34), (15, true, 12), (16, true, 12), (17, true, 12), (18, true, 12), (19, true, 54), (20, true, 68), (21, true, 116), (22, true, 192), (23, true, 204), (24, true, 116), (28, true, 12), (29, true, 12), (30, true, 12), (31, true, 12), (32, true, 68), (33, true, 54), (34, true, 76), (35, true, 58), (36, true, 52), (37, true, 64), (38, true, 18), (39, true, 24), (40, true, 34), (41, true, 88), (42, true, 76), (43, true, 46), (44, true, 12), (45, true, 18), (46, true, 6), (47, true, 24), (48, true, 12), (49, true, 76), (50, true, 58), (51, true, 24), (52, true, 24), (53, true, 12), (54, true, 88), (55, true, 14), (56, true, 20), (57, true, 88), (58, true, 34), (59, true, 122), (61, true, 12), (62, true, 49), (63, true, 88), (64, true, 88), (65, true, 28), (66, true, 88), (67, true, 88), (68, true, 512), (69, false, 116)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R255J149t4_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t4_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 4 ++ [⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 4 ++ [⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t4_sparse4)
    (cert := [(0, true, 18), (1, true, 18), (2, true, 18), (3, true, 18), (4, true, 18), (5, true, 10), (7, true, 16), (8, true, 6), (9, true, 18), (10, true, 2), (11, true, 2), (12, true, 18), (13, true, 18), (15, true, 4), (16, true, 4), (17, true, 4), (18, true, 4), (19, true, 18), (25, true, 18), (26, true, 14), (27, true, 18), (28, true, 4), (29, true, 4), (30, true, 4), (31, true, 4), (32, true, 18), (34, true, 14), (35, true, 8), (36, true, 6), (37, true, 10), (38, true, 6), (39, true, 8), (41, true, 18), (42, true, 14), (43, true, 4), (44, true, 4), (45, true, 6), (46, true, 2), (47, true, 8), (48, true, 4), (49, true, 14), (50, true, 8), (51, true, 8), (52, true, 8), (53, true, 4), (54, true, 18), (58, true, 18), (60, true, 18), (61, true, 4), (62, true, 5), (63, true, 18), (66, true, 18), (67, true, 18), (69, true, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R255J149t4_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
