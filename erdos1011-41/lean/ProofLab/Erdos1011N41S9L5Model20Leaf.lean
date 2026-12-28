import ProofLab.Erdos1011N41S9L5Model20Defs
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

set_option maxRecDepth 65536 in
/-- 모델 20 (n41S9L5Model20, e=15) 케이스 0 (enum): t=41, S=511, W'=41, F'=[], exc=[], caps=(15,15). -/
theorem erdos1011N41S9L5StructuredM20_case0_leaf0_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ (erdos1011StructuredRowsWithFams 9 erdos1011N41S9L5Model20Edges erdos1011N41S9L5Model20Fams 41 511 41 [] [] 15 15), r.Satisfies x)
    (hbounds : ∀ j, j < (erdos1011StructuredUb 9 erdos1011N41S9L5Model20Edges 41 511 41 []).length →
      0 ≤ x j ∧ x j ≤ ((erdos1011StructuredUb 9 erdos1011N41S9L5Model20Edges 41 511 41 [])[j]?.getD 0 : Int))
    (hidx : ∀ r ∈ (erdos1011StructuredRowsWithFams 9 erdos1011N41S9L5Model20Edges erdos1011N41S9L5Model20Fams 41 511 41 [] [] 15 15), ∀ p ∈ r.coeffs, p.1 < 256) :
    False :=
  erdos1011_structured_infeasible_of_check 8 [(220, true, 1), (242, false, 1), (243, false, 55), (244, false, 1), (245, false, 110), (246, false, 1), (248, false, 1), (250, true, 1), (251, true, 1), (255, true, 1), (259, true, 1), (260, true, 1), (262, true, 1), (263, true, 1), (264, true, 1), (265, true, 1), (267, true, 1), (268, true, 1), (269, true, 1), (270, true, 1), (271, true, 1), (272, true, 1), (273, true, 1), (284, true, 1), (289, true, 1), (292, true, 1), (293, true, 1), (294, true, 1), (297, true, 1), (298, true, 1), (299, true, 1), (305, false, 1), (367, true, 2), (413, true, 1)] [(2, false, 1), (3, false, 1), (4, false, 1), (6, false, 1), (7, false, 1), (8, false, 1), (11, false, 1), (16, false, 1), (24, false, 1), (25, false, 1), (26, false, 1), (27, false, 1), (28, false, 1), (29, false, 1), (31, false, 1), (32, false, 1), (33, false, 1), (36, false, 1), (37, false, 1), (38, false, 1), (41, false, 1), (46, false, 1), (50, false, 1), (51, false, 1), (52, false, 1), (112, false, 1), (116, false, 1), (120, true, 1), (125, true, 1), (129, true, 1), (130, true, 2), (132, true, 1), (133, true, 1), (134, false, 2), (135, false, 1), (136, false, 1), (138, false, 1), (139, false, 1), (141, false, 1), (146, false, 1), (154, true, 1), (155, true, 1), (159, true, 1), (160, false, 1), (162, false, 1)] erdos1011N41S9L5Model20_U_eq erdos1011N41S9L5Model20_Data_eq erdos1011N41S9L5Model20_M_eq (by decide +kernel) x hrows hbounds hidx
#print axioms erdos1011N41S9L5StructuredM20_case0_leaf0_infeasible
