import ProofLab.Erdos1011N41S9L5Model50Defs
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

set_option maxRecDepth 65536 in
/-- 모델 50 (n41S9L5Model50, e=15) 케이스 0 (enum): t=41, S=511, W'=41, F'=[], exc=[], caps=(15,15). -/
theorem erdos1011N41S9L5StructuredM50_case0_leaf0_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ (erdos1011StructuredRowsWithFams 9 erdos1011N41S9L5Model50Edges erdos1011N41S9L5Model50Fams 41 511 41 [] [] 15 15), r.Satisfies x)
    (hbounds : ∀ j, j < (erdos1011StructuredUb 9 erdos1011N41S9L5Model50Edges 41 511 41 []).length →
      0 ≤ x j ∧ x j ≤ ((erdos1011StructuredUb 9 erdos1011N41S9L5Model50Edges 41 511 41 [])[j]?.getD 0 : Int))
    (hidx : ∀ r ∈ (erdos1011StructuredRowsWithFams 9 erdos1011N41S9L5Model50Edges erdos1011N41S9L5Model50Fams 41 511 41 [] [] 15 15), ∀ p ∈ r.coeffs, p.1 < 256) :
    False :=
  erdos1011_structured_infeasible_of_check 8 [(220, true, 1), (242, false, 1), (243, false, 55), (244, false, 1), (245, false, 110), (246, false, 1), (248, true, 1), (249, true, 1), (250, true, 1), (251, true, 1), (252, true, 1), (253, true, 1), (255, true, 1), (256, true, 1), (260, true, 1), (271, true, 1), (272, true, 1), (273, true, 1), (274, true, 1), (275, true, 1), (276, true, 1), (277, true, 1), (279, true, 1), (280, true, 1), (281, true, 1), (285, true, 1), (287, true, 1), (289, true, 1), (290, true, 1), (291, true, 1), (303, false, 1), (411, true, 1), (413, true, 2)] [(6, false, 1), (9, false, 1), (10, false, 1), (11, false, 1), (13, false, 1), (14, false, 1), (15, false, 1), (16, false, 1), (17, false, 1), (18, false, 1), (19, false, 1), (20, false, 1), (21, false, 1), (22, false, 1), (30, false, 1), (34, false, 1), (35, false, 1), (36, false, 1), (38, false, 1), (40, false, 1), (44, false, 1), (45, false, 1), (46, false, 1), (47, false, 1), (48, false, 1), (49, false, 1), (50, false, 1), (52, false, 1), (113, true, 1), (115, true, 1), (119, false, 1), (124, false, 2), (125, false, 1), (126, false, 1), (128, false, 1), (130, false, 1), (135, true, 1), (136, true, 1), (137, true, 2), (139, true, 1), (143, true, 1), (144, false, 1), (153, true, 1), (154, false, 2), (155, false, 1), (156, false, 1), (158, false, 1), (160, false, 1), (162, false, 1)] erdos1011N41S9L5Model50_U_eq erdos1011N41S9L5Model50_Data_eq erdos1011N41S9L5Model50_M_eq (by decide +kernel) x hrows hbounds hidx
#print axioms erdos1011N41S9L5StructuredM50_case0_leaf0_infeasible
