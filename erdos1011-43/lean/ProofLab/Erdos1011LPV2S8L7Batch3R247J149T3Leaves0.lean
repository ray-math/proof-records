import ProofLab.Erdos1011LPV2S8L7Batch3R247J149T3RowsEq
import ProofLab.Erdos1011PricingLPLeaf

/- s8l7 R247 J149 t3: reflected Farkas checks, part 0. -/

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l7_R247J149t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 247 149 3 ++ [⟨[(136, (1 : Int))], some (1 : Int), none⟩, ⟨[(133, (1 : Int))], some (1 : Int), none⟩, ⟨[(237, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 247 149 3 ++ [⟨[(136, (1 : Int))], some (1 : Int), none⟩, ⟨[(133, (1 : Int))], some (1 : Int), none⟩, ⟨[(237, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011LP_s8l7_R247J149t3_rows_eq] at hrows hidx
  exact erdos1011_lp_leaf_infeasible_rows erdos1011LP_s8l7_R247J149t3_rows [⟨[(136, (1 : Int))], some (1 : Int), none⟩, ⟨[(133, (1 : Int))], some (1 : Int), none⟩, ⟨[(237, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 30), (21, true, 30), (23, true, 28), (36, true, 6), (43, true, 4), (46, true, 28), (52, true, 34), (55, true, 4), (56, true, 2), (66, true, 6), (79, true, 68), (83, true, 52), (90, true, 6), (92, true, 2), (97, true, 6), (105, true, 6), (108, true, 6), (148, true, 4), (149, true, 2), (156, true, 6), (165, true, 24), (170, true, 2), (173, true, 24), (178, true, 24), (185, true, 2), (188, true, 2), (189, true, 24), (199, true, 2), (206, true, 6), (214, true, 6), (221, true, 6), (232, true, 6), (288, true, 3), (472, true, 6), (473, true, 12), (475, true, 12), (476, true, 30), (477, true, 4), (481, true, 2), (490, true, 6), (492, true, 24), (622, false, 52), (623, false, 68), (624, false, 24)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l7_R247J149t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 247 149 3 ++ [⟨[(136, (1 : Int))], some (1 : Int), none⟩, ⟨[(133, (1 : Int))], some (1 : Int), none⟩, ⟨[(237, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 247 149 3 ++ [⟨[(136, (1 : Int))], some (1 : Int), none⟩, ⟨[(133, (1 : Int))], some (1 : Int), none⟩, ⟨[(237, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011LP_s8l7_R247J149t3_rows_eq] at hrows hidx
  exact erdos1011_lp_leaf_infeasible_rows erdos1011LP_s8l7_R247J149t3_rows [⟨[(136, (1 : Int))], some (1 : Int), none⟩, ⟨[(133, (1 : Int))], some (1 : Int), none⟩, ⟨[(237, (1 : Int))], none, some (0 : Int)⟩]
    [(5, true, 2), (15, true, 2), (22, true, 2), (43, true, 2), (52, true, 2), (55, true, 2), (66, true, 2), (90, true, 2), (97, true, 2), (105, true, 2), (108, true, 2), (134, true, 2), (136, true, 2), (156, true, 2), (288, true, 1), (475, true, 2), (476, true, 2), (477, true, 2), (624, true, 4)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l7_R247J149t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 247 149 3 ++ [⟨[(136, (1 : Int))], some (1 : Int), none⟩, ⟨[(133, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 247 149 3 ++ [⟨[(136, (1 : Int))], some (1 : Int), none⟩, ⟨[(133, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011LP_s8l7_R247J149t3_rows_eq] at hrows hidx
  exact erdos1011_lp_leaf_infeasible_rows erdos1011LP_s8l7_R247J149t3_rows [⟨[(136, (1 : Int))], some (1 : Int), none⟩, ⟨[(133, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 34), (11, true, 12), (21, true, 10), (30, true, 4), (43, true, 24), (46, true, 4), (52, true, 34), (55, true, 24), (56, true, 6), (66, true, 30), (80, true, 30), (90, true, 30), (97, true, 30), (105, true, 30), (108, true, 30), (134, true, 6), (148, true, 10), (159, true, 30), (170, true, 6), (185, true, 6), (188, true, 6), (199, true, 6), (205, true, 10), (213, true, 10), (218, true, 8), (220, true, 2), (227, true, 10), (288, true, 15), (472, true, 12), (473, true, 34), (475, true, 40), (476, true, 30), (477, true, 24), (490, true, 10), (534, true, 6), (623, true, 30)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l7_R247J149t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 247 149 3 ++ [⟨[(136, (1 : Int))], none, some (0 : Int)⟩, ⟨[(118, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 247 149 3 ++ [⟨[(136, (1 : Int))], none, some (0 : Int)⟩, ⟨[(118, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011LP_s8l7_R247J149t3_rows_eq] at hrows hidx
  exact erdos1011_lp_leaf_infeasible_rows erdos1011LP_s8l7_R247J149t3_rows [⟨[(136, (1 : Int))], none, some (0 : Int)⟩, ⟨[(118, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 6), (21, true, 4), (36, true, 10), (43, true, 4), (46, true, 2), (52, true, 10), (56, true, 6), (66, true, 10), (70, true, 2), (90, true, 10), (92, true, 4), (97, true, 10), (105, true, 8), (108, true, 10), (123, true, 30), (139, true, 2), (149, true, 6), (156, true, 10), (170, true, 6), (186, true, 4), (189, true, 4), (197, true, 6), (205, true, 6), (213, true, 4), (214, true, 4), (218, true, 8), (227, true, 6), (288, true, 5), (472, true, 10), (473, true, 16), (475, true, 16), (476, true, 10), (477, true, 4), (481, true, 4), (490, true, 6), (496, true, 2), (623, false, 2), (624, false, 30)]
    [(172, false, 2)] (by decide +kernel) x
    hrows hbounds hidx

