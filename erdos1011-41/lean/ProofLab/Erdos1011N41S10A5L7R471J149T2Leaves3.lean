import ProofLab.Erdos1011N41S10A5L7R471J149T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R471J149t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 471 149 2 ++ [⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 471 149 2 ++ [⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R471J149t2_sparse3)
    (cert := [(1, true, 45), (2, true, 90), (3, true, 45), (4, true, 45), (5, true, 45), (6, true, 90), (7, true, 45), (8, true, 90), (9, true, 90), (10, true, 54), (11, true, 144), (13, true, 45), (14, true, 90), (15, true, 9), (16, true, 36), (17, true, 18), (18, true, 90), (19, true, 90), (20, true, 54), (21, true, 22), (22, true, 122), (23, true, 1638), (26, true, 22), (27, true, 122), (29, true, 144), (32, true, 144), (34, true, 144), (36, true, 156), (37, true, 132), (39, true, 36), (40, true, 90), (41, true, 54), (42, true, 144), (45, true, 144), (48, true, 144), (51, true, 18), (52, true, 90), (53, true, 36), (54, true, 288), (57, true, 144), (58, true, 72), (59, true, 72), (60, true, 288), (62, true, 90), (64, true, 54), (66, true, 288), (67, true, 144), (70, true, 44), (72, true, 100), (73, true, 34), (74, true, 166), (75, true, 22), (76, true, 66), (77, true, 76), (78, true, 10), (79, true, 166), (80, true, 44), (82, true, 72), (84, true, 81), (85, true, 90), (88, false, 144), (89, true, 36), (90, false, 1638)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R471J149t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R471J149t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 471 149 2 ++ [⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 471 149 2 ++ [⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R471J149t2_sparse3)
    (cert := [(0, true, 27), (1, true, 27), (2, true, 54), (3, true, 27), (4, true, 27), (5, true, 27), (6, true, 54), (7, true, 27), (8, true, 54), (9, true, 54), (10, true, 36), (11, true, 34), (12, true, 56), (14, true, 36), (15, true, 54), (16, true, 36), (17, true, 54), (20, true, 90), (21, true, 34), (22, true, 56), (24, true, 486), (25, true, 666), (27, true, 56), (28, true, 34), (30, true, 90), (31, true, 432), (32, true, 90), (33, true, 90), (35, true, 22), (36, true, 56), (38, true, 102), (39, true, 18), (40, true, 54), (41, true, 36), (43, true, 90), (44, true, 54), (46, true, 18), (47, true, 18), (49, true, 54), (50, true, 36), (51, true, 90), (55, true, 180), (56, true, 90), (59, true, 90), (61, true, 180), (62, true, 36), (63, true, 54), (65, true, 180), (67, true, 22), (68, true, 22), (69, true, 46), (71, true, 90), (75, true, 170), (76, true, 10), (77, true, 2), (79, true, 56), (81, true, 36), (82, true, 45), (83, true, 18), (85, true, 54), (86, false, 432), (88, false, 90), (89, true, 18), (90, true, 486), (91, false, 666)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R471J149t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
