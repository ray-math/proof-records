import ProofLab.Erdos1011N41S9L5Model26Defs
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

set_option maxRecDepth 65536 in
/-- 모델 26 (n41S9L5Model26, e=15) 케이스 0 (enum): t=41, S=511, W'=41, F'=[], exc=[], caps=(15,15). -/
theorem erdos1011N41S9L5StructuredM26_case0_leaf0_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ (erdos1011StructuredRowsWithFams 9 erdos1011N41S9L5Model26Edges erdos1011N41S9L5Model26Fams 41 511 41 [] [] 15 15), r.Satisfies x)
    (hbounds : ∀ j, j < (erdos1011StructuredUb 9 erdos1011N41S9L5Model26Edges 41 511 41 []).length →
      0 ≤ x j ∧ x j ≤ ((erdos1011StructuredUb 9 erdos1011N41S9L5Model26Edges 41 511 41 [])[j]?.getD 0 : Int))
    (hidx : ∀ r ∈ (erdos1011StructuredRowsWithFams 9 erdos1011N41S9L5Model26Edges erdos1011N41S9L5Model26Fams 41 511 41 [] [] 15 15), ∀ p ∈ r.coeffs, p.1 < 256) :
    False :=
  erdos1011_structured_infeasible_of_check 8 [(220, true, 1), (242, false, 1), (243, false, 55), (244, false, 1), (245, false, 110), (246, false, 1), (248, false, 1), (250, true, 1), (251, true, 1), (252, true, 1), (253, true, 1), (257, true, 1), (258, true, 1), (269, true, 1), (274, true, 1), (276, true, 1), (277, true, 1), (278, true, 1), (279, true, 1), (280, true, 1), (281, true, 1), (285, true, 1), (289, true, 1), (290, true, 1), (291, true, 1), (293, true, 1), (294, true, 1), (295, true, 1), (297, true, 1), (300, true, 1), (301, true, 1), (305, false, 1), (357, true, 2), (415, true, 1)] [(4, false, 1), (5, false, 1), (6, false, 1), (9, false, 1), (10, false, 1), (11, false, 1), (12, false, 1), (13, false, 1), (14, false, 1), (16, false, 1), (17, false, 1), (18, false, 1), (20, false, 1), (21, false, 1), (22, false, 1), (23, false, 1), (32, false, 1), (33, false, 1), (34, false, 1), (38, false, 1), (42, false, 1), (46, false, 1), (48, false, 1), (49, false, 1), (52, false, 1), (113, true, 1), (114, false, 1), (119, false, 2), (120, false, 1), (121, false, 1), (123, false, 1), (124, false, 1), (126, false, 1), (131, false, 1), (137, true, 1), (138, true, 1), (139, true, 2), (141, true, 1), (142, false, 1), (147, true, 1), (151, true, 1), (155, true, 1), (158, false, 1), (161, true, 1), (162, false, 1)] erdos1011N41S9L5Model26_U_eq erdos1011N41S9L5Model26_Data_eq erdos1011N41S9L5Model26_M_eq (by decide +kernel) x hrows hbounds hidx
#print axioms erdos1011N41S9L5StructuredM26_case0_leaf0_infeasible
