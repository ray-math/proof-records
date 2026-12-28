import ProofLab.Erdos1011N41S9L7Model20Defs
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

set_option maxRecDepth 65536 in
/-- 모델 20 (n41S9L7Model20, e=15) 케이스 0 (enum): t=41, S=511, W'=41, F'=[], exc=[], caps=(15,15). -/
theorem erdos1011N41S9L7StructuredM20_case0_leaf0_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ (erdos1011StructuredRowsWithFams 9 erdos1011N41S9L7Model20Edges erdos1011N41S9L7Model20Fams 41 511 41 [] [] 15 15), r.Satisfies x)
    (hbounds : ∀ j, j < (erdos1011StructuredUb 9 erdos1011N41S9L7Model20Edges 41 511 41 []).length →
      0 ≤ x j ∧ x j ≤ ((erdos1011StructuredUb 9 erdos1011N41S9L7Model20Edges 41 511 41 [])[j]?.getD 0 : Int))
    (hidx : ∀ r ∈ (erdos1011StructuredRowsWithFams 9 erdos1011N41S9L7Model20Edges erdos1011N41S9L7Model20Fams 41 511 41 [] [] 15 15), ∀ p ∈ r.coeffs, p.1 < 256) :
    False :=
  erdos1011_structured_infeasible_of_check 8 [(220, true, 1), (242, false, 1), (243, false, 55), (244, false, 1), (245, false, 110), (246, false, 1), (248, true, 1), (250, true, 1), (251, true, 1), (252, true, 1), (254, true, 1), (255, true, 1), (256, true, 1), (257, true, 1), (258, true, 1), (260, true, 1), (264, true, 1), (265, true, 1), (267, true, 1), (268, true, 1), (277, true, 1), (282, true, 1), (287, true, 1), (289, true, 1), (290, true, 1), (291, true, 1), (298, true, 1), (300, true, 1), (301, true, 1), (302, true, 1), (303, false, 1), (367, true, 1), (401, true, 2)] [(1, false, 1), (5, false, 1), (11, false, 1), (13, false, 1), (14, false, 1), (15, false, 1), (18, false, 1), (21, false, 1), (22, false, 1), (23, false, 1), (24, false, 1), (25, false, 1), (26, false, 1), (27, false, 1), (28, false, 1), (30, false, 1), (32, false, 1), (33, false, 1), (35, false, 1), (36, false, 1), (37, false, 1), (38, false, 1), (40, false, 1), (44, false, 1), (46, false, 1), (47, false, 1), (49, false, 1), (51, false, 1), (111, false, 2), (113, true, 1), (115, false, 1), (117, true, 1), (118, true, 1), (119, true, 2), (121, false, 1), (122, true, 1), (125, false, 1), (130, true, 1), (131, false, 2), (132, false, 1), (133, false, 1), (134, false, 1), (136, false, 1), (140, false, 1), (145, false, 1), (147, false, 1), (153, true, 1), (156, false, 1), (164, true, 1)] erdos1011N41S9L7Model20_U_eq erdos1011N41S9L7Model20_Data_eq erdos1011N41S9L7Model20_M_eq (by decide +kernel) x hrows hbounds hidx
#print axioms erdos1011N41S9L7StructuredM20_case0_leaf0_infeasible
