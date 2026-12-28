import ProofLab.Erdos1011N41S9L7Model26Defs
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

set_option maxRecDepth 65536 in
/-- 모델 26 (n41S9L7Model26, e=15) 케이스 0 (enum): t=41, S=511, W'=41, F'=[], exc=[], caps=(15,15). -/
theorem erdos1011N41S9L7StructuredM26_case0_leaf0_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ (erdos1011StructuredRowsWithFams 9 erdos1011N41S9L7Model26Edges erdos1011N41S9L7Model26Fams 41 511 41 [] [] 15 15), r.Satisfies x)
    (hbounds : ∀ j, j < (erdos1011StructuredUb 9 erdos1011N41S9L7Model26Edges 41 511 41 []).length →
      0 ≤ x j ∧ x j ≤ ((erdos1011StructuredUb 9 erdos1011N41S9L7Model26Edges 41 511 41 [])[j]?.getD 0 : Int))
    (hidx : ∀ r ∈ (erdos1011StructuredRowsWithFams 9 erdos1011N41S9L7Model26Edges erdos1011N41S9L7Model26Fams 41 511 41 [] [] 15 15), ∀ p ∈ r.coeffs, p.1 < 256) :
    False :=
  erdos1011_structured_infeasible_of_check 8 [(220, true, 1), (242, false, 1), (243, false, 55), (244, false, 1), (245, false, 110), (246, false, 1), (248, true, 1), (249, true, 1), (250, true, 1), (251, true, 1), (254, true, 1), (255, true, 1), (256, true, 1), (257, true, 1), (258, true, 1), (259, true, 1), (263, true, 1), (264, true, 1), (267, true, 1), (268, true, 1), (272, true, 1), (275, true, 1), (276, true, 1), (277, true, 1), (288, true, 1), (293, true, 1), (297, true, 1), (300, true, 1), (301, true, 1), (302, true, 1), (303, false, 1), (391, true, 1), (405, true, 2)] [(4, false, 1), (5, false, 1), (12, false, 1), (13, false, 1), (14, false, 1), (17, false, 1), (18, false, 1), (21, false, 1), (22, false, 1), (23, false, 1), (25, false, 1), (26, false, 1), (30, false, 1), (32, false, 1), (33, false, 1), (34, false, 1), (35, false, 1), (36, false, 1), (37, false, 1), (38, false, 1), (39, false, 1), (41, false, 1), (42, false, 1), (44, false, 1), (46, false, 1), (47, false, 1), (48, false, 1), (51, false, 1), (113, true, 1), (114, false, 2), (115, false, 1), (117, true, 1), (118, true, 1), (119, true, 2), (121, true, 1), (122, false, 1), (127, false, 1), (130, true, 1), (131, false, 1), (135, false, 1), (139, true, 1), (142, false, 2), (143, false, 1), (144, false, 1), (146, false, 1), (147, false, 1), (151, false, 1), (156, false, 1), (164, true, 1)] erdos1011N41S9L7Model26_U_eq erdos1011N41S9L7Model26_Data_eq erdos1011N41S9L7Model26_M_eq (by decide +kernel) x hrows hbounds hidx
#print axioms erdos1011N41S9L7StructuredM26_case0_leaf0_infeasible
