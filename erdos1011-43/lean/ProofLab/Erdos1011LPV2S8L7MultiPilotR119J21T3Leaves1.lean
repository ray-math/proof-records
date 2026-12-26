import ProofLab.Erdos1011LPV2S8L7MultiPilotR119J21T3RowsEq
import ProofLab.Erdos1011PricingLPLeaf

/- s8l7 R119 J21 t3: reflected Farkas checks, part 1. -/

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l7_R119J21t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 119 21 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 119 21 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011LP_s8l7_R119J21t3_rows_eq] at hrows hidx
  exact erdos1011_lp_leaf_infeasible_rows erdos1011LP_s8l7_R119J21t3_rows [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 6), (21, true, 4), (30, true, 4), (36, true, 6), (43, true, 4), (46, true, 6), (52, true, 4), (56, true, 2), (101, true, 6), (122, true, 4), (134, true, 2), (139, true, 6), (160, true, 2), (161, true, 4), (165, true, 2), (174, true, 2), (178, true, 2), (185, true, 2), (186, true, 4), (188, true, 2), (202, true, 6), (212, true, 4), (213, true, 2), (330, true, 3), (472, true, 6), (474, true, 4), (494, true, 2), (641, true, 6), (642, true, 4), (643, true, 6)]
    [] (by decide +kernel) x
    hrows hbounds hidx

