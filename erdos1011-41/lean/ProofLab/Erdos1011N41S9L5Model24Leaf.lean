import ProofLab.Erdos1011N41S9L5Model24Defs
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

set_option maxRecDepth 65536 in
/-- 모델 24 (n41S9L5Model24, e=15) 케이스 0 (enum): t=41, S=511, W'=41, F'=[], exc=[], caps=(15,15). -/
theorem erdos1011N41S9L5StructuredM24_case0_leaf0_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ (erdos1011StructuredRowsWithFams 9 erdos1011N41S9L5Model24Edges erdos1011N41S9L5Model24Fams 41 511 41 [] [] 15 15), r.Satisfies x)
    (hbounds : ∀ j, j < (erdos1011StructuredUb 9 erdos1011N41S9L5Model24Edges 41 511 41 []).length →
      0 ≤ x j ∧ x j ≤ ((erdos1011StructuredUb 9 erdos1011N41S9L5Model24Edges 41 511 41 [])[j]?.getD 0 : Int))
    (hidx : ∀ r ∈ (erdos1011StructuredRowsWithFams 9 erdos1011N41S9L5Model24Edges erdos1011N41S9L5Model24Fams 41 511 41 [] [] 15 15), ∀ p ∈ r.coeffs, p.1 < 256) :
    False :=
  erdos1011_structured_infeasible_of_check 8 [(212, true, 1), (234, false, 1), (235, false, 53), (236, false, 1), (237, false, 53), (238, false, 1), (239, false, 53), (240, true, 1), (242, true, 1), (243, true, 1), (248, true, 1), (253, true, 1), (256, true, 1), (261, true, 1), (268, true, 1), (269, true, 1), (270, true, 1), (271, true, 1), (272, true, 1), (273, true, 1), (275, true, 1), (276, true, 1), (277, true, 1), (279, true, 1), (280, true, 1), (281, true, 1), (282, true, 1), (284, true, 1), (285, true, 1), (286, true, 1), (287, true, 1), (289, true, 1), (291, true, 1), (293, false, 1), (325, true, 1), (341, true, 1), (347, true, 1)] [(1, false, 1), (4, false, 1), (5, false, 1), (6, false, 1), (7, false, 1), (9, false, 1), (10, false, 1), (11, false, 1), (12, false, 1), (14, false, 1), (17, false, 1), (18, false, 1), (19, false, 1), (20, false, 1), (22, false, 1), (24, false, 1), (25, false, 1), (27, false, 1), (34, false, 1), (38, false, 1), (43, false, 1), (48, false, 1), (50, false, 1), (52, false, 1), (107, false, 2), (109, true, 1), (111, false, 1), (113, false, 1), (115, false, 1), (117, false, 1), (123, false, 1), (125, false, 1), (130, false, 1), (136, true, 1), (137, true, 1), (138, true, 2), (143, true, 1), (147, true, 1), (152, true, 1), (154, false, 1)] erdos1011N41S9L5Model24_U_eq erdos1011N41S9L5Model24_Data_eq erdos1011N41S9L5Model24_M_eq (by decide +kernel) x hrows hbounds hidx
#print axioms erdos1011N41S9L5StructuredM24_case0_leaf0_infeasible
