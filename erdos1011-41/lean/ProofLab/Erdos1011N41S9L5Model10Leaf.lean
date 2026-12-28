import ProofLab.Erdos1011N41S9L5Model10Defs
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

set_option maxRecDepth 65536 in
/-- 모델 10 (n41S9L5Model10, e=15) 케이스 0 (enum): t=41, S=511, W'=41, F'=[], exc=[], caps=(15,15). -/
theorem erdos1011N41S9L5StructuredM10_case0_leaf0_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ (erdos1011StructuredRowsWithFams 9 erdos1011N41S9L5Model10Edges erdos1011N41S9L5Model10Fams 41 511 41 [] [] 15 15), r.Satisfies x)
    (hbounds : ∀ j, j < (erdos1011StructuredUb 9 erdos1011N41S9L5Model10Edges 41 511 41 []).length →
      0 ≤ x j ∧ x j ≤ ((erdos1011StructuredUb 9 erdos1011N41S9L5Model10Edges 41 511 41 [])[j]?.getD 0 : Int))
    (hidx : ∀ r ∈ (erdos1011StructuredRowsWithFams 9 erdos1011N41S9L5Model10Edges erdos1011N41S9L5Model10Fams 41 511 41 [] [] 15 15), ∀ p ∈ r.coeffs, p.1 < 256) :
    False :=
  erdos1011_structured_infeasible_of_check 8 [(220, true, 1), (242, false, 1), (243, false, 55), (244, false, 1), (245, false, 110), (246, false, 1), (248, true, 1), (250, true, 1), (251, true, 1), (252, true, 1), (256, true, 1), (265, true, 1), (266, true, 1), (267, true, 1), (268, true, 1), (269, true, 1), (270, true, 1), (274, true, 1), (276, true, 1), (281, true, 1), (288, true, 1), (290, true, 1), (291, true, 1), (292, true, 1), (294, true, 1), (295, true, 1), (296, true, 1), (297, true, 1), (299, true, 1), (301, true, 1), (303, false, 1), (335, true, 1), (381, true, 2)] [(1, false, 1), (5, false, 1), (6, false, 1), (7, false, 1), (9, false, 1), (10, false, 1), (11, false, 1), (12, false, 1), (13, false, 1), (14, false, 1), (16, false, 1), (23, false, 1), (24, false, 1), (25, false, 1), (27, false, 1), (29, false, 1), (30, false, 1), (31, false, 1), (32, false, 1), (34, false, 1), (36, false, 1), (37, false, 1), (39, false, 1), (41, false, 1), (45, false, 1), (50, false, 1), (52, false, 1), (54, false, 1), (111, false, 2), (113, true, 1), (115, false, 1), (117, false, 1), (119, false, 2), (120, false, 1), (121, false, 1), (122, false, 1), (124, false, 1), (128, true, 1), (129, true, 1), (130, true, 2), (132, true, 1), (133, false, 1), (139, false, 1), (141, false, 1), (146, false, 1), (154, true, 1), (158, true, 1), (160, false, 1), (161, true, 1)] erdos1011N41S9L5Model10_U_eq erdos1011N41S9L5Model10_Data_eq erdos1011N41S9L5Model10_M_eq (by decide +kernel) x hrows hbounds hidx
#print axioms erdos1011N41S9L5StructuredM10_case0_leaf0_infeasible
