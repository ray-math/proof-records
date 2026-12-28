import ProofLab.Erdos1011N41S9L5Model12Defs
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

set_option maxRecDepth 65536 in
/-- 모델 12 (n41S9L5Model12, e=15) 케이스 0 (enum): t=41, S=511, W'=41, F'=[], exc=[], caps=(15,15). -/
theorem erdos1011N41S9L5StructuredM12_case0_leaf0_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ (erdos1011StructuredRowsWithFams 9 erdos1011N41S9L5Model12Edges erdos1011N41S9L5Model12Fams 41 511 41 [] [] 15 15), r.Satisfies x)
    (hbounds : ∀ j, j < (erdos1011StructuredUb 9 erdos1011N41S9L5Model12Edges 41 511 41 []).length →
      0 ≤ x j ∧ x j ≤ ((erdos1011StructuredUb 9 erdos1011N41S9L5Model12Edges 41 511 41 [])[j]?.getD 0 : Int))
    (hidx : ∀ r ∈ (erdos1011StructuredRowsWithFams 9 erdos1011N41S9L5Model12Edges erdos1011N41S9L5Model12Fams 41 511 41 [] [] 15 15), ∀ p ∈ r.coeffs, p.1 < 256) :
    False :=
  erdos1011_structured_infeasible_of_check 8 [(212, true, 1), (234, false, 1), (235, false, 53), (236, false, 1), (237, false, 53), (238, false, 1), (239, false, 53), (240, true, 1), (241, true, 1), (242, true, 1), (243, true, 1), (245, true, 1), (247, true, 1), (248, true, 1), (252, true, 1), (254, true, 1), (255, true, 1), (256, true, 1), (257, true, 1), (258, true, 1), (259, true, 1), (261, true, 1), (262, true, 1), (263, true, 1), (267, true, 1), (272, true, 1), (274, true, 1), (275, true, 1), (276, true, 1), (277, true, 1), (279, true, 1), (280, true, 1), (281, true, 1), (293, false, 1), (393, true, 1), (397, true, 1), (399, true, 1)] [(4, false, 1), (6, false, 1), (9, false, 1), (10, false, 1), (11, false, 1), (13, false, 1), (20, false, 1), (24, false, 1), (25, false, 1), (26, false, 1), (28, false, 1), (29, false, 1), (30, false, 1), (31, false, 1), (33, false, 1), (38, false, 1), (42, false, 1), (43, false, 1), (44, false, 1), (45, false, 1), (46, false, 1), (47, false, 1), (48, false, 1), (50, false, 1), (109, true, 1), (115, false, 1), (122, true, 1), (123, true, 1), (124, true, 2), (129, true, 1), (130, false, 1), (135, false, 1), (142, true, 1), (147, true, 1), (148, false, 2), (149, false, 1), (150, false, 1), (152, false, 1), (154, false, 1), (156, false, 1)] erdos1011N41S9L5Model12_U_eq erdos1011N41S9L5Model12_Data_eq erdos1011N41S9L5Model12_M_eq (by decide +kernel) x hrows hbounds hidx
#print axioms erdos1011N41S9L5StructuredM12_case0_leaf0_infeasible
