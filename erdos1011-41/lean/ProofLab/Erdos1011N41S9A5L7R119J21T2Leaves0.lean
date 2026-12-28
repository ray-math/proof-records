import ProofLab.Erdos1011N41S9A5L7R119J21T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R119J21t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 119 21 2 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 119 21 2 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R119J21t2_sparse0)
    (cert := [(0, true, 28), (2, true, 28), (3, true, 26), (4, true, 2), (6, true, 2), (7, true, 26), (8, true, 2), (10, true, 28), (11, true, 58), (12, true, 58), (13, true, 10), (15, true, 28), (17, true, 58), (18, true, 10), (19, true, 2), (20, true, 30), (21, true, 460), (24, true, 10), (26, true, 86), (29, true, 10), (30, true, 10), (32, true, 10), (33, true, 86), (35, true, 28), (37, true, 58), (38, true, 8), (39, true, 28), (40, true, 18), (41, true, 14), (42, true, 28), (44, true, 86), (47, true, 30), (48, true, 28), (49, true, 28), (50, true, 172), (52, true, 10), (54, true, 28), (55, true, 28), (56, true, 14), (57, true, 8), (58, true, 18), (59, true, 10), (61, true, 28), (62, true, 50), (63, true, 18), (64, true, 10), (65, true, 33), (67, true, 28), (68, false, 2), (69, false, 30), (71, false, 10), (75, false, 460)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R119J21t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R119J21t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 119 21 2 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 119 21 2 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R119J21t2_sparse0)
    (cert := [(0, true, 44), (1, true, 44), (4, true, 44), (5, true, 44), (8, true, 44), (9, true, 44), (11, true, 46), (12, true, 30), (14, true, 20), (16, true, 44), (17, true, 30), (18, true, 20), (20, true, 2), (22, true, 44), (23, true, 326), (25, true, 20), (27, true, 74), (28, true, 20), (30, true, 20), (31, true, 20), (34, true, 74), (35, true, 44), (36, true, 30), (39, true, 4), (40, true, 24), (41, true, 24), (42, true, 42), (43, true, 14), (45, true, 16), (46, true, 44), (48, true, 74), (51, true, 148), (52, true, 18), (53, true, 2), (55, true, 44), (57, true, 6), (58, true, 44), (60, true, 20), (61, true, 44), (62, true, 46), (63, true, 4), (64, true, 20), (65, true, 17), (66, true, 44), (67, true, 44), (69, false, 2), (71, false, 20), (75, true, 44), (76, false, 326)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R119J21t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
