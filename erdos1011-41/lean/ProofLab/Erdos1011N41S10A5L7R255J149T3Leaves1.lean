import ProofLab.Erdos1011N41S10A5L7R255J149T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t3_sparse1)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 4), (3, true, 4), (5, true, 4), (6, true, 1), (7, true, 2), (8, true, 3), (9, true, 4), (10, true, 3), (11, true, 2), (13, true, 2), (14, true, 4), (16, true, 4), (17, true, 4), (18, true, 4), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 4), (27, true, 4), (28, true, 2), (29, true, 4), (30, true, 2), (32, true, 2), (33, true, 9), (34, true, 2), (37, true, 4), (39, true, 6), (41, true, 2), (42, true, 2), (43, true, 2), (44, true, 2), (45, true, 2), (46, true, 4), (49, true, 6), (53, true, 3), (54, true, 1), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 2), (60, true, 2), (61, true, 2), (63, true, 4), (67, true, 4), (68, true, 4), (69, true, 2), (71, true, 4), (73, true, 4), (74, true, 4), (75, true, 4), (76, false, 4), (77, false, 4), (78, false, 9)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R255J149t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t3_sparse1)
    (cert := [(0, true, 20), (2, true, 20), (3, true, 20), (4, true, 20), (5, true, 20), (6, true, 20), (9, true, 20), (11, true, 10), (12, true, 20), (13, true, 20), (14, true, 20), (15, true, 10), (17, true, 10), (18, true, 20), (19, true, 30), (24, true, 10), (25, true, 20), (26, true, 20), (27, true, 20), (29, true, 30), (31, true, 180), (35, true, 10), (36, true, 50), (38, true, 22), (39, true, 22), (40, true, 6), (41, true, 20), (42, true, 20), (43, true, 10), (47, true, 50), (48, true, 22), (49, true, 22), (50, true, 6), (51, true, 2), (52, true, 2), (58, true, 20), (59, true, 30), (62, true, 10), (64, true, 20), (65, true, 20), (66, true, 50), (68, true, 50), (70, true, 25), (72, true, 20), (74, true, 20), (75, true, 30), (79, false, 10), (81, false, 180)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R255J149t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
