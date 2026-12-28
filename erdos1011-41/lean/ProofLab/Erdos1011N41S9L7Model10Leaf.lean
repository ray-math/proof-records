import ProofLab.Erdos1011N41S9L7Model10Defs
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

set_option maxRecDepth 65536 in
/-- 모델 10 (n41S9L7Model10, e=15) 케이스 0 (enum): t=41, S=511, W'=41, F'=[], exc=[], caps=(15,15). -/
theorem erdos1011N41S9L7StructuredM10_case0_leaf0_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ (erdos1011StructuredRowsWithFams 9 erdos1011N41S9L7Model10Edges erdos1011N41S9L7Model10Fams 41 511 41 [] [] 15 15), r.Satisfies x)
    (hbounds : ∀ j, j < (erdos1011StructuredUb 9 erdos1011N41S9L7Model10Edges 41 511 41 []).length →
      0 ≤ x j ∧ x j ≤ ((erdos1011StructuredUb 9 erdos1011N41S9L7Model10Edges 41 511 41 [])[j]?.getD 0 : Int))
    (hidx : ∀ r ∈ (erdos1011StructuredRowsWithFams 9 erdos1011N41S9L7Model10Edges erdos1011N41S9L7Model10Fams 41 511 41 [] [] 15 15), ∀ p ∈ r.coeffs, p.1 < 256) :
    False :=
  erdos1011_structured_infeasible_of_check 8 [(220, true, 1), (242, false, 1), (243, false, 55), (244, false, 1), (245, false, 110), (246, false, 1), (248, true, 1), (250, true, 1), (251, true, 1), (252, true, 1), (258, true, 1), (261, true, 1), (262, true, 1), (264, true, 1), (266, true, 1), (270, true, 1), (271, true, 1), (272, true, 1), (273, true, 1), (275, true, 1), (276, true, 1), (277, true, 1), (278, true, 1), (279, true, 1), (289, true, 1), (296, true, 1), (298, true, 1), (299, true, 1), (300, true, 1), (302, true, 1), (303, false, 1), (383, true, 2), (391, true, 1)] [(1, false, 1), (5, false, 1), (6, false, 1), (7, false, 1), (8, false, 1), (9, false, 1), (11, false, 1), (12, false, 1), (15, false, 1), (17, false, 1), (19, false, 1), (20, false, 1), (26, false, 1), (32, false, 1), (33, false, 1), (34, false, 1), (35, false, 1), (36, false, 1), (37, false, 1), (38, false, 1), (40, false, 1), (42, false, 1), (44, false, 1), (45, false, 1), (46, false, 1), (47, false, 1), (49, false, 1), (53, false, 1), (111, false, 2), (113, true, 1), (115, false, 1), (116, false, 1), (118, false, 1), (122, false, 1), (127, false, 1), (128, true, 1), (133, true, 1), (134, true, 1), (135, true, 2), (139, true, 1), (141, true, 1), (142, false, 2), (143, false, 1), (144, false, 1), (145, false, 1), (147, false, 1), (152, false, 1), (155, false, 1), (162, true, 1)] erdos1011N41S9L7Model10_U_eq erdos1011N41S9L7Model10_Data_eq erdos1011N41S9L7Model10_M_eq (by decide +kernel) x hrows hbounds hidx
#print axioms erdos1011N41S9L7StructuredM10_case0_leaf0_infeasible
