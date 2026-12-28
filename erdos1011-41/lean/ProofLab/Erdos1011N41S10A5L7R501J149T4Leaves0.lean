import ProofLab.Erdos1011N41S10A5L7R501J149T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 4 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(776, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(808, (1 : Int))], some (1 : Int), none⟩, ⟨[(820, (1 : Int))], some (1 : Int), none⟩, ⟨[(824, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 4 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(776, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(808, (1 : Int))], some (1 : Int), none⟩, ⟨[(820, (1 : Int))], some (1 : Int), none⟩, ⟨[(824, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R501J149t4_sparse0)
    (cert := [(0, true, 66), (1, true, 18), (3, true, 66), (4, true, 48), (5, true, 18), (6, true, 66), (7, true, 66), (8, true, 48), (10, true, 66), (11, true, 66), (12, true, 66), (13, true, 18), (14, true, 88), (16, true, 30), (17, true, 30), (18, true, 66), (19, true, 18), (20, true, 4), (21, true, 66), (22, true, 30), (25, true, 792), (28, true, 154), (30, true, 10), (31, true, 20), (32, true, 30), (33, true, 26), (34, true, 26), (35, true, 66), (37, true, 66), (38, true, 30), (39, true, 48), (40, true, 30), (42, true, 10), (43, true, 36), (44, true, 6), (45, true, 132), (46, true, 154), (48, true, 66), (49, true, 88), (52, true, 66), (53, true, 66), (54, true, 22), (55, true, 154), (58, true, 66), (59, true, 26), (60, true, 62), (61, true, 114), (62, true, 40), (63, true, 308), (65, true, 18), (66, true, 30), (68, true, 30), (69, true, 46), (70, true, 66), (71, true, 36), (72, true, 36), (73, true, 30), (74, true, 47), (76, true, 62), (79, false, 48), (83, false, 18), (87, false, 792)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R501J149t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 4 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(776, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(808, (1 : Int))], some (1 : Int), none⟩, ⟨[(820, (1 : Int))], some (1 : Int), none⟩, ⟨[(824, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(942, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 4 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(776, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(808, (1 : Int))], some (1 : Int), none⟩, ⟨[(820, (1 : Int))], some (1 : Int), none⟩, ⟨[(824, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(942, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R501J149t4_sparse0)
    (cert := [(2, true, 16), (3, true, 16), (6, true, 16), (7, true, 16), (9, true, 16), (10, true, 16), (11, true, 16), (12, true, 16), (13, true, 16), (14, true, 12), (15, true, 9), (17, true, 9), (19, true, 16), (20, true, 12), (23, true, 7), (24, true, 2), (26, true, 16), (27, true, 124), (29, true, 28), (30, true, 9), (32, true, 9), (33, true, 7), (34, true, 7), (36, true, 7), (37, true, 16), (38, true, 9), (40, true, 7), (41, true, 2), (43, true, 7), (45, true, 30), (47, true, 28), (48, true, 16), (50, true, 4), (51, true, 8), (52, true, 16), (53, true, 12), (56, true, 4), (57, true, 24), (58, true, 16), (59, true, 12), (61, true, 28), (64, true, 56), (65, true, 16), (66, true, 9), (67, true, 9), (69, true, 16), (70, true, 5), (72, true, 16), (73, true, 9), (74, true, 5), (75, true, 16), (76, true, 4), (77, true, 16), (83, false, 16), (87, true, 16), (92, false, 124)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R501J149t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
