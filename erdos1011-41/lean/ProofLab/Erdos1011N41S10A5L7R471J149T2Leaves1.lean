import ProofLab.Erdos1011N41S10A5L7R471J149T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R471J149t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 471 149 2 ++ [⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 471 149 2 ++ [⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R471J149t2_sparse1)
    (cert := [(0, true, 144), (1, true, 144), (2, true, 90), (3, true, 90), (4, true, 90), (5, true, 180), (6, true, 270), (7, true, 36), (8, true, 18), (9, true, 54), (10, true, 18), (11, true, 36), (12, true, 54), (13, true, 54), (14, true, 270), (15, true, 54), (16, true, 54), (17, true, 54), (18, true, 18), (19, true, 36), (21, true, 18), (22, true, 36), (26, true, 54), (27, true, 36), (28, true, 18), (29, true, 54), (30, true, 54), (31, true, 36), (32, true, 18), (33, true, 270), (34, true, 360), (35, true, 270), (36, true, 4), (37, true, 262), (38, true, 274), (39, true, 1314), (40, true, 54), (41, true, 270), (42, true, 54), (43, true, 54), (44, true, 54), (45, true, 90), (46, true, 90), (47, true, 90), (48, true, 270), (49, true, 90), (50, true, 180), (51, true, 54), (52, true, 54), (53, true, 54), (54, true, 54), (55, true, 54), (56, true, 54), (57, true, 54), (58, true, 54), (59, true, 90), (60, true, 450), (61, true, 270), (62, true, 4), (63, true, 262), (64, true, 4), (65, true, 266), (66, true, 274), (67, true, 130), (68, true, 4), (69, true, 274), (70, true, 12), (71, true, 8), (72, true, 102), (73, true, 54), (74, true, 54), (75, true, 54), (76, true, 54), (77, true, 54), (78, true, 54), (79, true, 54), (80, true, 54), (81, true, 54), (82, true, 135), (83, true, 144), (84, true, 144), (85, true, 144), (86, true, 144), (87, true, 90), (88, true, 54), (89, false, 360), (92, false, 1314), (95, false, 54), (96, false, 54), (97, true, 540)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R471J149t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R471J149t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 471 149 2 ++ [⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 471 149 2 ++ [⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R471J149t2_sparse1)
    (cert := [(20, true, 1), (23, true, 1), (24, true, 1), (25, true, 1), (95, false, 1), (96, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R471J149t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
