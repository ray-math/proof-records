import ProofLab.Erdos1011N41S9L7Model7Defs
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

set_option maxRecDepth 65536 in
/-- 모델 7 (n41S9L7Model7, e=15) 케이스 0 (enum): t=41, S=511, W'=41, F'=[], exc=[], caps=(15,15). -/
theorem erdos1011N41S9L7StructuredM7_case0_leaf0_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ (erdos1011StructuredRowsWithFams 9 erdos1011N41S9L7Model7Edges erdos1011N41S9L7Model7Fams 41 511 41 [] [] 15 15), r.Satisfies x)
    (hbounds : ∀ j, j < (erdos1011StructuredUb 9 erdos1011N41S9L7Model7Edges 41 511 41 []).length →
      0 ≤ x j ∧ x j ≤ ((erdos1011StructuredUb 9 erdos1011N41S9L7Model7Edges 41 511 41 [])[j]?.getD 0 : Int))
    (hidx : ∀ r ∈ (erdos1011StructuredRowsWithFams 9 erdos1011N41S9L7Model7Edges erdos1011N41S9L7Model7Fams 41 511 41 [] [] 15 15), ∀ p ∈ r.coeffs, p.1 < 256) :
    False :=
  erdos1011_structured_infeasible_of_check 8 [(212, true, 1), (234, false, 1), (235, false, 53), (236, false, 1), (237, false, 53), (238, false, 1), (239, false, 53), (240, true, 1), (242, true, 1), (243, true, 1), (244, true, 1), (250, true, 1), (253, true, 1), (254, true, 1), (258, true, 1), (262, true, 1), (263, true, 1), (264, true, 1), (265, true, 1), (267, true, 1), (268, true, 1), (269, true, 1), (270, true, 1), (271, true, 1), (276, true, 1), (281, true, 1), (284, true, 1), (286, true, 1), (287, true, 1), (288, true, 1), (290, true, 1), (291, true, 1), (292, true, 1), (293, false, 1), (337, true, 1), (373, true, 1), (381, true, 1)] [(1, false, 1), (5, false, 1), (6, false, 1), (7, false, 1), (8, false, 1), (9, false, 1), (11, false, 1), (12, false, 1), (15, false, 1), (16, false, 1), (17, false, 1), (19, false, 1), (20, false, 1), (26, false, 1), (32, false, 1), (33, false, 1), (34, false, 1), (35, false, 1), (37, false, 1), (38, false, 1), (40, false, 1), (42, false, 1), (45, false, 1), (49, false, 1), (107, false, 2), (109, true, 1), (111, false, 1), (112, false, 1), (114, false, 1), (118, false, 1), (123, false, 1), (129, true, 1), (130, true, 1), (131, true, 2), (135, true, 1), (138, false, 1), (140, false, 1), (143, false, 1), (154, true, 1), (158, true, 1)] erdos1011N41S9L7Model7_U_eq erdos1011N41S9L7Model7_Data_eq erdos1011N41S9L7Model7_M_eq (by decide +kernel) x hrows hbounds hidx
#print axioms erdos1011N41S9L7StructuredM7_case0_leaf0_infeasible
