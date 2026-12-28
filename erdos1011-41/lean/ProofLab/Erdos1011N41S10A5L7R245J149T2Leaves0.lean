import ProofLab.Erdos1011N41S10A5L7R245J149T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R245J149t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 245 149 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 245 149 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R245J149t2_sparse0)
    (cert := [(0, true, 20), (1, true, 20), (2, true, 20), (3, true, 20), (5, true, 20), (7, true, 20), (8, true, 20), (9, true, 20), (10, true, 20), (11, true, 20), (12, true, 30), (13, true, 8), (15, true, 8), (16, true, 20), (17, true, 10), (18, true, 20), (19, true, 270), (22, true, 8), (23, true, 8), (24, true, 50), (27, true, 50), (30, true, 8), (31, true, 8), (32, true, 20), (33, true, 2), (34, true, 12), (35, true, 4), (36, true, 20), (39, true, 8), (40, true, 8), (42, true, 12), (44, true, 20), (45, true, 10), (47, true, 4), (48, true, 12), (50, true, 50), (53, true, 50), (55, true, 20), (56, true, 20), (57, true, 10), (59, true, 50), (61, true, 20), (63, true, 20), (64, true, 10), (65, true, 10), (66, true, 20), (67, true, 20), (68, true, 4), (69, true, 21), (70, true, 20), (71, true, 20), (72, true, 20), (73, true, 20), (74, true, 20), (76, false, 270)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R245J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R245J149t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 245 149 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 245 149 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R245J149t2_sparse0)
    (cert := [(0, true, 60), (1, true, 30), (4, true, 30), (5, true, 60), (6, true, 30), (7, true, 60), (8, true, 60), (9, true, 60), (10, true, 60), (11, true, 60), (12, true, 10), (13, true, 52), (14, true, 6), (15, true, 46), (16, true, 10), (18, true, 60), (20, true, 60), (21, true, 52), (23, true, 52), (25, true, 10), (26, true, 60), (28, true, 30), (29, true, 40), (30, true, 52), (31, true, 52), (32, true, 38), (33, true, 8), (34, true, 8), (35, true, 8), (36, true, 60), (37, true, 8), (38, true, 22), (39, true, 22), (40, true, 14), (41, true, 38), (43, true, 60), (44, true, 54), (46, true, 8), (49, true, 40), (51, true, 30), (52, true, 60), (54, true, 10), (55, true, 20), (56, true, 50), (58, true, 10), (60, true, 60), (61, true, 30), (62, true, 40), (65, true, 60), (67, true, 10), (68, true, 26), (69, true, 9), (70, true, 30), (71, true, 60), (72, true, 60), (73, true, 60), (74, true, 60), (76, true, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R245J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
