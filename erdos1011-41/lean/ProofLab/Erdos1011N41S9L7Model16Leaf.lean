import ProofLab.Erdos1011N41S9L7Model16Defs
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

set_option maxRecDepth 65536 in
/-- 모델 16 (n41S9L7Model16, e=15) 케이스 0 (enum): t=41, S=511, W'=41, F'=[], exc=[], caps=(15,15). -/
theorem erdos1011N41S9L7StructuredM16_case0_leaf0_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ (erdos1011StructuredRowsWithFams 9 erdos1011N41S9L7Model16Edges erdos1011N41S9L7Model16Fams 41 511 41 [] [] 15 15), r.Satisfies x)
    (hbounds : ∀ j, j < (erdos1011StructuredUb 9 erdos1011N41S9L7Model16Edges 41 511 41 []).length →
      0 ≤ x j ∧ x j ≤ ((erdos1011StructuredUb 9 erdos1011N41S9L7Model16Edges 41 511 41 [])[j]?.getD 0 : Int))
    (hidx : ∀ r ∈ (erdos1011StructuredRowsWithFams 9 erdos1011N41S9L7Model16Edges erdos1011N41S9L7Model16Fams 41 511 41 [] [] 15 15), ∀ p ∈ r.coeffs, p.1 < 256) :
    False :=
  erdos1011_structured_infeasible_of_check 8 [(212, true, 1), (234, false, 1), (235, false, 53), (236, false, 1), (237, false, 53), (238, false, 1), (239, false, 53), (240, true, 1), (242, true, 1), (243, true, 1), (244, true, 1), (250, true, 1), (253, true, 1), (257, true, 1), (258, true, 1), (262, true, 1), (267, true, 1), (272, true, 1), (275, true, 1), (276, true, 1), (277, true, 1), (278, true, 1), (280, true, 1), (281, true, 1), (282, true, 1), (283, true, 1), (285, true, 1), (286, true, 1), (287, true, 1), (289, true, 1), (290, true, 1), (291, true, 1), (292, true, 1), (293, false, 1), (337, true, 1), (355, true, 1), (363, true, 1)] [(1, false, 1), (5, false, 1), (6, false, 1), (7, false, 1), (8, false, 1), (9, false, 1), (11, false, 1), (12, false, 1), (14, false, 1), (15, false, 1), (16, false, 1), (19, false, 1), (20, false, 1), (23, false, 1), (24, false, 1), (25, false, 1), (26, false, 1), (28, false, 1), (29, false, 1), (31, false, 1), (33, false, 1), (39, false, 1), (44, false, 1), (48, false, 1), (107, false, 2), (109, true, 1), (111, false, 1), (112, false, 1), (114, false, 1), (118, false, 1), (122, false, 1), (129, false, 1), (131, false, 1), (134, false, 1), (142, true, 1), (143, true, 1), (144, true, 2), (148, true, 1), (153, true, 1), (157, true, 1)] erdos1011N41S9L7Model16_U_eq erdos1011N41S9L7Model16_Data_eq erdos1011N41S9L7Model16_M_eq (by decide +kernel) x hrows hbounds hidx
#print axioms erdos1011N41S9L7StructuredM16_case0_leaf0_infeasible
