import ProofLab.Erdos1011N41S9L7Model24Defs
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

set_option maxRecDepth 65536 in
/-- 모델 24 (n41S9L7Model24, e=15) 케이스 0 (enum): t=41, S=511, W'=41, F'=[], exc=[], caps=(15,15). -/
theorem erdos1011N41S9L7StructuredM24_case0_leaf0_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ (erdos1011StructuredRowsWithFams 9 erdos1011N41S9L7Model24Edges erdos1011N41S9L7Model24Fams 41 511 41 [] [] 15 15), r.Satisfies x)
    (hbounds : ∀ j, j < (erdos1011StructuredUb 9 erdos1011N41S9L7Model24Edges 41 511 41 []).length →
      0 ≤ x j ∧ x j ≤ ((erdos1011StructuredUb 9 erdos1011N41S9L7Model24Edges 41 511 41 [])[j]?.getD 0 : Int))
    (hidx : ∀ r ∈ (erdos1011StructuredRowsWithFams 9 erdos1011N41S9L7Model24Edges erdos1011N41S9L7Model24Fams 41 511 41 [] [] 15 15), ∀ p ∈ r.coeffs, p.1 < 256) :
    False :=
  erdos1011_structured_infeasible_of_check 8 [(212, true, 1), (234, false, 1), (235, false, 53), (236, false, 1), (237, false, 53), (238, false, 1), (239, false, 53), (240, true, 1), (241, true, 1), (242, true, 1), (243, true, 1), (246, true, 1), (247, true, 1), (248, true, 1), (249, true, 1), (251, true, 1), (252, true, 1), (256, true, 1), (259, true, 1), (263, true, 1), (266, true, 1), (267, true, 1), (268, true, 1), (271, true, 1), (275, true, 1), (278, true, 1), (279, true, 1), (280, true, 1), (282, true, 1), (287, true, 1), (290, true, 1), (291, true, 1), (292, true, 1), (293, false, 1), (355, true, 1), (381, true, 1), (391, true, 1)] [(4, false, 1), (5, false, 1), (10, false, 1), (13, false, 1), (14, false, 1), (15, false, 1), (17, false, 1), (18, false, 1), (20, false, 1), (21, false, 1), (22, false, 1), (24, false, 1), (25, false, 1), (29, false, 1), (32, false, 1), (33, false, 1), (34, false, 1), (36, false, 1), (37, false, 1), (41, false, 1), (44, false, 1), (45, false, 1), (46, false, 1), (49, false, 1), (109, true, 1), (110, false, 2), (111, false, 1), (113, true, 1), (114, true, 1), (115, true, 2), (119, false, 1), (123, false, 1), (126, false, 1), (130, false, 1), (134, true, 1), (138, false, 1), (142, false, 1), (146, true, 1), (150, false, 1), (158, true, 1)] erdos1011N41S9L7Model24_U_eq erdos1011N41S9L7Model24_Data_eq erdos1011N41S9L7Model24_M_eq (by decide +kernel) x hrows hbounds hidx
#print axioms erdos1011N41S9L7StructuredM24_case0_leaf0_infeasible
