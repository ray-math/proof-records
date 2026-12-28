import ProofLab.Erdos1011N41S9L5Model36Defs
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

set_option maxRecDepth 65536 in
/-- 모델 36 (n41S9L5Model36, e=15) 케이스 0 (enum): t=41, S=511, W'=41, F'=[], exc=[], caps=(15,15). -/
theorem erdos1011N41S9L5StructuredM36_case0_leaf0_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ (erdos1011StructuredRowsWithFams 9 erdos1011N41S9L5Model36Edges erdos1011N41S9L5Model36Fams 41 511 41 [] [] 15 15), r.Satisfies x)
    (hbounds : ∀ j, j < (erdos1011StructuredUb 9 erdos1011N41S9L5Model36Edges 41 511 41 []).length →
      0 ≤ x j ∧ x j ≤ ((erdos1011StructuredUb 9 erdos1011N41S9L5Model36Edges 41 511 41 [])[j]?.getD 0 : Int))
    (hidx : ∀ r ∈ (erdos1011StructuredRowsWithFams 9 erdos1011N41S9L5Model36Edges erdos1011N41S9L5Model36Fams 41 511 41 [] [] 15 15), ∀ p ∈ r.coeffs, p.1 < 256) :
    False :=
  erdos1011_structured_infeasible_of_check 8 [(220, true, 1), (242, false, 1), (243, false, 55), (244, false, 1), (245, false, 110), (246, false, 1), (248, true, 1), (250, true, 1), (251, true, 1), (252, true, 1), (256, true, 1), (257, true, 1), (258, true, 1), (259, true, 1), (260, true, 1), (261, true, 1), (262, true, 1), (267, true, 1), (271, true, 1), (272, true, 1), (273, true, 1), (285, true, 1), (287, true, 1), (292, true, 1), (294, true, 1), (295, true, 1), (296, true, 1), (297, true, 1), (299, true, 1), (301, true, 1), (303, false, 1), (369, true, 1), (389, true, 2)] [(1, false, 1), (5, false, 1), (6, false, 1), (7, false, 1), (15, false, 1), (16, false, 1), (17, false, 1), (18, false, 1), (20, false, 1), (22, false, 1), (26, false, 1), (27, false, 1), (28, false, 1), (29, false, 1), (30, false, 1), (31, false, 1), (33, false, 1), (34, false, 1), (35, false, 1), (36, false, 1), (38, false, 1), (40, false, 1), (41, false, 1), (43, false, 1), (45, false, 1), (50, false, 1), (52, false, 1), (54, false, 1), (111, false, 2), (113, true, 1), (115, false, 1), (117, false, 1), (120, true, 1), (121, true, 1), (122, true, 2), (124, true, 1), (125, false, 1), (127, false, 1), (135, true, 1), (136, false, 2), (137, false, 1), (138, false, 1), (139, false, 1), (141, false, 1), (144, false, 1), (150, false, 1), (158, true, 1), (160, false, 1), (161, true, 1)] erdos1011N41S9L5Model36_U_eq erdos1011N41S9L5Model36_Data_eq erdos1011N41S9L5Model36_M_eq (by decide +kernel) x hrows hbounds hidx
#print axioms erdos1011N41S9L5StructuredM36_case0_leaf0_infeasible
