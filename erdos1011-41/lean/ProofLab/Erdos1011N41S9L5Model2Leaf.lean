import ProofLab.Erdos1011N41S9L5Model2Defs
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

set_option maxRecDepth 65536 in
/-- 모델 2 (n41S9L5Model2, e=15) 케이스 0 (enum): t=41, S=511, W'=41, F'=[], exc=[], caps=(15,15). -/
theorem erdos1011N41S9L5StructuredM2_case0_leaf0_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ (erdos1011StructuredRowsWithFams 9 erdos1011N41S9L5Model2Edges erdos1011N41S9L5Model2Fams 41 511 41 [] [] 15 15), r.Satisfies x)
    (hbounds : ∀ j, j < (erdos1011StructuredUb 9 erdos1011N41S9L5Model2Edges 41 511 41 []).length →
      0 ≤ x j ∧ x j ≤ ((erdos1011StructuredUb 9 erdos1011N41S9L5Model2Edges 41 511 41 [])[j]?.getD 0 : Int))
    (hidx : ∀ r ∈ (erdos1011StructuredRowsWithFams 9 erdos1011N41S9L5Model2Edges erdos1011N41S9L5Model2Fams 41 511 41 [] [] 15 15), ∀ p ∈ r.coeffs, p.1 < 256) :
    False :=
  erdos1011_structured_infeasible_of_check 8 [(220, true, 1), (242, false, 1), (243, false, 55), (244, false, 1), (245, false, 110), (246, false, 1), (248, true, 1), (250, true, 1), (251, true, 1), (252, true, 1), (256, true, 1), (269, true, 1), (276, true, 1), (277, true, 1), (278, true, 1), (279, true, 1), (280, true, 1), (281, true, 1), (282, true, 1), (286, true, 1), (288, true, 1), (290, true, 1), (291, true, 1), (292, true, 1), (294, true, 1), (295, true, 1), (296, true, 1), (297, true, 1), (299, true, 1), (301, true, 1), (303, false, 1), (335, true, 1), (357, true, 2)] [(1, false, 1), (5, false, 1), (6, false, 1), (7, false, 1), (9, false, 1), (10, false, 1), (11, false, 1), (12, false, 1), (13, false, 1), (14, false, 1), (16, false, 1), (17, false, 1), (18, false, 1), (19, false, 1), (20, false, 1), (22, false, 1), (24, false, 1), (25, false, 1), (27, false, 1), (35, false, 1), (36, false, 1), (37, false, 1), (39, false, 1), (41, false, 1), (45, false, 1), (50, false, 1), (52, false, 1), (54, false, 1), (111, false, 2), (113, true, 1), (115, false, 1), (117, false, 1), (119, false, 2), (120, false, 1), (121, false, 1), (122, false, 1), (124, false, 1), (127, false, 1), (129, false, 1), (134, false, 1), (140, true, 1), (141, true, 1), (142, true, 2), (144, true, 1), (145, false, 1), (154, true, 1), (158, true, 1), (160, false, 1), (161, true, 1)] erdos1011N41S9L5Model2_U_eq erdos1011N41S9L5Model2_Data_eq erdos1011N41S9L5Model2_M_eq (by decide +kernel) x hrows hbounds hidx
#print axioms erdos1011N41S9L5StructuredM2_case0_leaf0_infeasible
