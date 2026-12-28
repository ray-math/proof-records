import ProofLab.Erdos1011N41S9L5Model14Defs
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

set_option maxRecDepth 65536 in
/-- 모델 14 (n41S9L5Model14, e=15) 케이스 0 (enum): t=41, S=511, W'=41, F'=[], exc=[], caps=(15,15). -/
theorem erdos1011N41S9L5StructuredM14_case0_leaf0_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ (erdos1011StructuredRowsWithFams 9 erdos1011N41S9L5Model14Edges erdos1011N41S9L5Model14Fams 41 511 41 [] [] 15 15), r.Satisfies x)
    (hbounds : ∀ j, j < (erdos1011StructuredUb 9 erdos1011N41S9L5Model14Edges 41 511 41 []).length →
      0 ≤ x j ∧ x j ≤ ((erdos1011StructuredUb 9 erdos1011N41S9L5Model14Edges 41 511 41 [])[j]?.getD 0 : Int))
    (hidx : ∀ r ∈ (erdos1011StructuredRowsWithFams 9 erdos1011N41S9L5Model14Edges erdos1011N41S9L5Model14Fams 41 511 41 [] [] 15 15), ∀ p ∈ r.coeffs, p.1 < 256) :
    False :=
  erdos1011_structured_infeasible_of_check 8 [(220, true, 1), (242, false, 1), (243, false, 55), (244, false, 1), (245, false, 110), (246, false, 1), (248, true, 1), (249, true, 1), (253, true, 1), (254, true, 1), (255, true, 1), (257, true, 1), (258, true, 1), (260, true, 1), (261, true, 1), (270, true, 1), (272, true, 1), (273, true, 1), (275, true, 1), (276, true, 1), (277, true, 1), (278, true, 1), (279, true, 1), (280, true, 1), (281, true, 1), (285, true, 1), (288, true, 1), (289, true, 1), (290, true, 1), (291, true, 1), (303, false, 1), (411, true, 2), (413, true, 1)] [(2, false, 1), (3, false, 1), (4, false, 1), (8, false, 1), (11, false, 1), (14, false, 1), (15, false, 1), (16, false, 1), (17, false, 1), (18, false, 1), (19, false, 1), (20, false, 1), (21, false, 1), (23, false, 1), (26, false, 1), (34, false, 1), (35, false, 1), (36, false, 1), (38, false, 1), (39, false, 1), (44, false, 1), (45, false, 1), (46, false, 1), (47, false, 1), (48, false, 1), (49, false, 1), (50, false, 1), (52, false, 1), (112, false, 1), (117, true, 1), (120, true, 1), (124, false, 2), (125, false, 1), (126, false, 1), (128, false, 1), (129, false, 1), (135, true, 1), (139, true, 1), (140, true, 2), (142, true, 1), (143, true, 1), (144, false, 1), (152, true, 1), (154, false, 2), (155, false, 1), (156, false, 1), (157, false, 1), (159, false, 1), (162, false, 1)] erdos1011N41S9L5Model14_U_eq erdos1011N41S9L5Model14_Data_eq erdos1011N41S9L5Model14_M_eq (by decide +kernel) x hrows hbounds hidx
#print axioms erdos1011N41S9L5StructuredM14_case0_leaf0_infeasible
