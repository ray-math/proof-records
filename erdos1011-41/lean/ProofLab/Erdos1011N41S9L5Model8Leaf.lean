import ProofLab.Erdos1011N41S9L5Model8Defs
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

set_option maxRecDepth 65536 in
/-- 모델 8 (n41S9L5Model8, e=15) 케이스 0 (enum): t=41, S=511, W'=41, F'=[], exc=[], caps=(15,15). -/
theorem erdos1011N41S9L5StructuredM8_case0_leaf0_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ (erdos1011StructuredRowsWithFams 9 erdos1011N41S9L5Model8Edges erdos1011N41S9L5Model8Fams 41 511 41 [] [] 15 15), r.Satisfies x)
    (hbounds : ∀ j, j < (erdos1011StructuredUb 9 erdos1011N41S9L5Model8Edges 41 511 41 []).length →
      0 ≤ x j ∧ x j ≤ ((erdos1011StructuredUb 9 erdos1011N41S9L5Model8Edges 41 511 41 [])[j]?.getD 0 : Int))
    (hidx : ∀ r ∈ (erdos1011StructuredRowsWithFams 9 erdos1011N41S9L5Model8Edges erdos1011N41S9L5Model8Fams 41 511 41 [] [] 15 15), ∀ p ∈ r.coeffs, p.1 < 256) :
    False :=
  erdos1011_structured_infeasible_of_check 8 [(220, true, 1), (242, false, 1), (243, false, 55), (244, false, 1), (245, false, 110), (246, false, 1), (248, false, 1), (250, true, 1), (255, true, 1), (269, true, 1), (270, true, 1), (272, true, 1), (273, true, 1), (277, true, 1), (279, true, 1), (280, true, 1), (282, true, 1), (283, true, 1), (287, true, 1), (289, true, 1), (290, true, 1), (291, true, 1), (292, true, 1), (293, true, 1), (295, true, 1), (296, true, 1), (297, true, 1), (299, true, 1), (300, true, 1), (301, true, 1), (302, true, 1), (305, false, 1), (337, true, 1), (343, true, 2)] [(1, false, 1), (2, false, 1), (3, false, 1), (4, false, 1), (6, false, 1), (7, false, 1), (8, false, 1), (9, false, 1), (10, false, 1), (11, false, 1), (12, false, 1), (13, false, 1), (14, false, 1), (16, false, 1), (21, false, 1), (24, false, 1), (25, false, 1), (26, false, 1), (31, false, 1), (34, false, 1), (35, false, 1), (36, false, 1), (44, false, 1), (53, false, 1), (54, false, 1), (112, false, 1), (116, false, 1), (117, false, 1), (119, false, 2), (120, false, 1), (121, false, 1), (122, false, 1), (124, false, 1), (126, false, 1), (130, true, 1), (134, false, 1), (140, true, 1), (144, false, 1), (149, true, 1), (150, true, 2), (152, true, 1), (153, true, 1), (157, true, 1), (158, true, 1), (162, true, 1)] erdos1011N41S9L5Model8_U_eq erdos1011N41S9L5Model8_Data_eq erdos1011N41S9L5Model8_M_eq (by decide +kernel) x hrows hbounds hidx
#print axioms erdos1011N41S9L5StructuredM8_case0_leaf0_infeasible
