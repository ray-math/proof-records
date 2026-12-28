import ProofLab.Erdos1011N41S9L7Model1Defs
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

set_option maxRecDepth 65536 in
/-- 모델 1 (n41S9L7Model1, e=15) 케이스 0 (enum): t=41, S=511, W'=41, F'=[], exc=[], caps=(15,15). -/
theorem erdos1011N41S9L7StructuredM1_case0_leaf0_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ (erdos1011StructuredRowsWithFams 9 erdos1011N41S9L7Model1Edges erdos1011N41S9L7Model1Fams 41 511 41 [] [] 15 15), r.Satisfies x)
    (hbounds : ∀ j, j < (erdos1011StructuredUb 9 erdos1011N41S9L7Model1Edges 41 511 41 []).length →
      0 ≤ x j ∧ x j ≤ ((erdos1011StructuredUb 9 erdos1011N41S9L7Model1Edges 41 511 41 [])[j]?.getD 0 : Int))
    (hidx : ∀ r ∈ (erdos1011StructuredRowsWithFams 9 erdos1011N41S9L7Model1Edges erdos1011N41S9L7Model1Fams 41 511 41 [] [] 15 15), ∀ p ∈ r.coeffs, p.1 < 256) :
    False :=
  erdos1011_structured_infeasible_of_check 8 [(220, true, 1), (242, false, 1), (243, false, 55), (244, false, 1), (245, false, 110), (246, false, 1), (248, true, 1), (250, true, 1), (251, true, 1), (252, true, 1), (258, true, 1), (261, true, 1), (262, true, 1), (264, true, 1), (266, true, 1), (279, true, 1), (283, true, 1), (284, true, 1), (285, true, 1), (286, true, 1), (288, true, 1), (289, true, 1), (290, true, 1), (291, true, 1), (292, true, 1), (296, true, 1), (298, true, 1), (299, true, 1), (300, true, 1), (302, true, 1), (303, false, 1), (363, true, 2), (371, true, 1)] [(1, false, 1), (5, false, 1), (6, false, 1), (7, false, 1), (8, false, 1), (9, false, 1), (11, false, 1), (12, false, 1), (15, false, 1), (17, false, 1), (19, false, 1), (20, false, 1), (22, false, 1), (23, false, 1), (24, false, 1), (25, false, 1), (26, false, 1), (27, false, 1), (28, false, 1), (30, false, 1), (32, false, 1), (34, false, 1), (39, false, 1), (45, false, 1), (46, false, 1), (47, false, 1), (49, false, 1), (53, false, 1), (111, false, 2), (113, true, 1), (115, false, 1), (116, false, 1), (118, false, 1), (122, false, 1), (127, false, 1), (128, true, 1), (132, false, 2), (133, false, 1), (134, false, 1), (135, false, 1), (137, false, 1), (142, false, 1), (146, true, 1), (147, true, 1), (148, true, 2), (152, true, 1), (154, true, 1), (155, false, 1), (162, true, 1)] erdos1011N41S9L7Model1_U_eq erdos1011N41S9L7Model1_Data_eq erdos1011N41S9L7Model1_M_eq (by decide +kernel) x hrows hbounds hidx
#print axioms erdos1011N41S9L7StructuredM1_case0_leaf0_infeasible
