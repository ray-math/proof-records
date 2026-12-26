import ProofLab.Erdos1011LPV2S8L7Batch3R247J149T3RowsEq
import ProofLab.Erdos1011PricingLPLeaf

/- s8l7 R247 J149 t3: reflected Farkas checks, part 1. -/

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l7_R247J149t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 247 149 3 ++ [⟨[(136, (1 : Int))], none, some (0 : Int)⟩, ⟨[(118, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 247 149 3 ++ [⟨[(136, (1 : Int))], none, some (0 : Int)⟩, ⟨[(118, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011LP_s8l7_R247J149t3_rows_eq] at hrows hidx
  exact erdos1011_lp_leaf_infeasible_rows erdos1011LP_s8l7_R247J149t3_rows [⟨[(136, (1 : Int))], none, some (0 : Int)⟩, ⟨[(118, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩]
    [(1, true, 2), (6, true, 2), (11, true, 4), (15, true, 4), (22, true, 4), (36, true, 6), (43, true, 8), (52, true, 10), (55, true, 6), (56, true, 2), (66, true, 10), (90, true, 10), (93, true, 2), (97, true, 10), (105, true, 10), (108, true, 10), (124, true, 8), (148, true, 2), (156, true, 10), (171, true, 2), (185, true, 2), (189, true, 2), (199, true, 2), (206, true, 2), (213, true, 2), (220, true, 2), (227, true, 2), (288, true, 5), (472, true, 2), (473, true, 12), (475, true, 12), (476, true, 10), (477, true, 8), (481, true, 2), (490, true, 2), (624, true, 8)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l7_R247J149t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 247 149 3 ++ [⟨[(136, (1 : Int))], none, some (0 : Int)⟩, ⟨[(118, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 247 149 3 ++ [⟨[(136, (1 : Int))], none, some (0 : Int)⟩, ⟨[(118, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011LP_s8l7_R247J149t3_rows_eq] at hrows hidx
  exact erdos1011_lp_leaf_infeasible_rows erdos1011LP_s8l7_R247J149t3_rows [⟨[(136, (1 : Int))], none, some (0 : Int)⟩, ⟨[(118, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 20), (11, true, 4), (15, true, 4), (21, true, 4), (24, true, 12), (36, true, 6), (52, true, 12), (55, true, 12), (56, true, 2), (66, true, 14), (71, true, 12), (84, true, 12), (90, true, 12), (92, true, 8), (96, true, 2), (97, true, 12), (105, true, 14), (108, true, 8), (109, true, 6), (159, true, 14), (170, true, 8), (185, true, 8), (189, true, 8), (197, true, 4), (199, true, 4), (288, true, 7), (472, true, 12), (473, true, 20), (475, true, 20), (476, true, 20), (477, true, 12), (481, true, 8), (622, true, 12), (623, true, 12)]
    [(140, false, 2)] (by decide +kernel) x
    hrows hbounds hidx

