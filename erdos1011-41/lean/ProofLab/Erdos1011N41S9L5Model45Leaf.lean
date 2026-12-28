import ProofLab.Erdos1011N41S9L5Model45Defs
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

set_option maxRecDepth 65536 in
/-- 모델 45 (n41S9L5Model45, e=15) 케이스 0 (enum): t=41, S=511, W'=41, F'=[], exc=[], caps=(15,15). -/
theorem erdos1011N41S9L5StructuredM45_case0_leaf0_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ (erdos1011StructuredRowsWithFams 9 erdos1011N41S9L5Model45Edges erdos1011N41S9L5Model45Fams 41 511 41 [] [] 15 15), r.Satisfies x)
    (hbounds : ∀ j, j < (erdos1011StructuredUb 9 erdos1011N41S9L5Model45Edges 41 511 41 []).length →
      0 ≤ x j ∧ x j ≤ ((erdos1011StructuredUb 9 erdos1011N41S9L5Model45Edges 41 511 41 [])[j]?.getD 0 : Int))
    (hidx : ∀ r ∈ (erdos1011StructuredRowsWithFams 9 erdos1011N41S9L5Model45Edges erdos1011N41S9L5Model45Fams 41 511 41 [] [] 15 15), ∀ p ∈ r.coeffs, p.1 < 256) :
    False :=
  erdos1011_structured_infeasible_of_check 8 [(220, true, 1), (242, false, 1), (243, false, 55), (244, false, 1), (245, false, 110), (246, false, 1), (248, true, 1), (249, true, 1), (252, true, 1), (253, true, 1), (255, true, 1), (257, true, 1), (258, true, 1), (261, true, 1), (263, true, 1), (264, true, 1), (267, true, 1), (269, true, 1), (270, true, 1), (272, true, 1), (273, true, 1), (274, true, 1), (281, true, 1), (283, true, 1), (285, true, 1), (287, true, 1), (288, true, 1), (289, true, 1), (290, true, 1), (291, true, 1), (303, false, 1), (407, true, 1), (411, true, 2)] [(2, false, 1), (3, false, 1), (6, false, 1), (8, false, 1), (11, false, 1), (12, false, 1), (14, false, 1), (17, false, 1), (18, false, 1), (20, false, 1), (23, false, 1), (27, false, 1), (28, false, 1), (29, false, 1), (30, false, 1), (31, false, 1), (32, false, 1), (34, false, 1), (36, false, 1), (38, false, 1), (44, false, 1), (45, false, 1), (46, false, 1), (47, false, 1), (48, false, 1), (49, false, 1), (50, false, 1), (52, false, 1), (112, false, 2), (113, false, 1), (115, true, 1), (118, false, 1), (120, true, 1), (121, false, 1), (126, true, 1), (127, false, 1), (131, true, 1), (132, true, 2), (135, true, 1), (137, false, 1), (139, false, 1), (151, true, 1), (153, true, 1), (154, false, 2), (155, false, 1), (156, false, 1), (157, false, 1), (159, false, 1), (162, false, 1)] erdos1011N41S9L5Model45_U_eq erdos1011N41S9L5Model45_Data_eq erdos1011N41S9L5Model45_M_eq (by decide +kernel) x hrows hbounds hidx
#print axioms erdos1011N41S9L5StructuredM45_case0_leaf0_infeasible
