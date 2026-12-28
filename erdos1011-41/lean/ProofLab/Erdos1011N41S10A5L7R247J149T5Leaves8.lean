import ProofLab.Erdos1011N41S10A5L7R247J149T5Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t5_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 5 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 5 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t5_sparse8)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (8, true, 2), (9, true, 2), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 1), (18, true, 1), (19, true, 1), (21, true, 2), (22, true, 19), (24, true, 1), (25, true, 1), (27, true, 1), (28, true, 2), (29, true, 2), (30, true, 1), (31, true, 1), (33, true, 1), (34, true, 1), (36, true, 1), (37, true, 3), (40, true, 1), (42, true, 1), (43, true, 1), (44, true, 1), (45, true, 2), (46, true, 1), (48, true, 1), (50, true, 3), (52, true, 1), (53, true, 2), (54, true, 1), (55, true, 1), (56, true, 1), (57, true, 2), (59, true, 1), (61, true, 1), (62, true, 3), (65, true, 1), (67, true, 3), (69, true, 1), (71, true, 3), (73, true, 1), (74, true, 2), (75, true, 1), (77, true, 2), (78, true, 2), (79, true, 1), (80, true, 2), (81, true, 4), (85, false, 19)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t5_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t5_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 5 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 5 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t5_sparse8)
    (cert := [(0, true, 20), (1, true, 20), (2, true, 20), (3, true, 20), (4, true, 20), (5, true, 20), (6, true, 20), (7, true, 15), (8, true, 20), (9, true, 20), (10, true, 1), (11, true, 10), (12, true, 1), (13, true, 10), (14, true, 10), (15, true, 1), (16, true, 1), (17, true, 1), (18, true, 1), (20, true, 1), (21, true, 20), (23, true, 20), (24, true, 10), (26, true, 1), (27, true, 10), (28, true, 20), (29, true, 20), (30, true, 10), (32, true, 1), (33, true, 1), (35, true, 1), (36, true, 1), (38, true, 18), (39, true, 3), (40, true, 10), (41, true, 1), (43, true, 1), (44, true, 10), (45, true, 20), (47, true, 1), (48, true, 1), (49, true, 9), (51, true, 12), (52, true, 10), (53, true, 20), (54, true, 10), (55, true, 10), (56, true, 10), (57, true, 20), (58, true, 1), (60, true, 1), (63, true, 16), (64, true, 5), (65, true, 1), (66, true, 18), (68, true, 3), (69, true, 1), (70, true, 8), (72, true, 13), (73, true, 1), (74, true, 20), (75, true, 1), (76, true, 9), (77, true, 20), (78, true, 20), (79, true, 4), (80, true, 20), (81, true, 40), (85, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t5_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
