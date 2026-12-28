import ProofLab.Erdos1011N41S9L5Model31Defs
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

set_option maxRecDepth 65536 in
/-- 모델 31 (n41S9L5Model31, e=15) 케이스 0 (enum): t=41, S=511, W'=41, F'=[], exc=[], caps=(15,15). -/
theorem erdos1011N41S9L5StructuredM31_case0_leaf0_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ (erdos1011StructuredRowsWithFams 9 erdos1011N41S9L5Model31Edges erdos1011N41S9L5Model31Fams 41 511 41 [] [] 15 15), r.Satisfies x)
    (hbounds : ∀ j, j < (erdos1011StructuredUb 9 erdos1011N41S9L5Model31Edges 41 511 41 []).length →
      0 ≤ x j ∧ x j ≤ ((erdos1011StructuredUb 9 erdos1011N41S9L5Model31Edges 41 511 41 [])[j]?.getD 0 : Int))
    (hidx : ∀ r ∈ (erdos1011StructuredRowsWithFams 9 erdos1011N41S9L5Model31Edges erdos1011N41S9L5Model31Fams 41 511 41 [] [] 15 15), ∀ p ∈ r.coeffs, p.1 < 256) :
    False :=
  erdos1011_structured_infeasible_of_check 8 [(212, true, 1), (234, false, 1), (235, false, 53), (236, false, 1), (237, false, 53), (238, false, 1), (239, false, 53), (240, true, 1), (242, true, 1), (243, true, 1), (248, true, 1), (253, true, 1), (256, true, 1), (257, true, 1), (258, true, 1), (259, true, 1), (260, true, 1), (261, true, 1), (263, true, 1), (264, true, 1), (265, true, 1), (270, true, 1), (277, true, 1), (279, true, 1), (280, true, 1), (281, true, 1), (282, true, 1), (284, true, 1), (285, true, 1), (286, true, 1), (287, true, 1), (289, true, 1), (291, true, 1), (293, false, 1), (325, true, 1), (359, true, 1), (365, true, 1)] [(1, false, 1), (4, false, 1), (5, false, 1), (6, false, 1), (7, false, 1), (9, false, 1), (10, false, 1), (11, false, 1), (12, false, 1), (14, false, 1), (22, false, 1), (26, false, 1), (27, false, 1), (28, false, 1), (29, false, 1), (31, false, 1), (33, false, 1), (34, false, 1), (36, false, 1), (38, false, 1), (43, false, 1), (48, false, 1), (50, false, 1), (52, false, 1), (107, false, 2), (109, true, 1), (111, false, 1), (113, false, 1), (115, false, 1), (117, false, 1), (124, true, 1), (125, true, 1), (126, true, 2), (131, true, 1), (132, false, 1), (134, false, 1), (139, false, 1), (147, true, 1), (152, true, 1), (154, false, 1)] erdos1011N41S9L5Model31_U_eq erdos1011N41S9L5Model31_Data_eq erdos1011N41S9L5Model31_M_eq (by decide +kernel) x hrows hbounds hidx
#print axioms erdos1011N41S9L5StructuredM31_case0_leaf0_infeasible
