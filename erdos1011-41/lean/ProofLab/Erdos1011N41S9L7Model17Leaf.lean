import ProofLab.Erdos1011N41S9L7Model17Defs
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

set_option maxRecDepth 65536 in
/-- 모델 17 (n41S9L7Model17, e=15) 케이스 0 (enum): t=41, S=511, W'=41, F'=[], exc=[], caps=(15,15). -/
theorem erdos1011N41S9L7StructuredM17_case0_leaf0_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ (erdos1011StructuredRowsWithFams 9 erdos1011N41S9L7Model17Edges erdos1011N41S9L7Model17Fams 41 511 41 [] [] 15 15), r.Satisfies x)
    (hbounds : ∀ j, j < (erdos1011StructuredUb 9 erdos1011N41S9L7Model17Edges 41 511 41 []).length →
      0 ≤ x j ∧ x j ≤ ((erdos1011StructuredUb 9 erdos1011N41S9L7Model17Edges 41 511 41 [])[j]?.getD 0 : Int))
    (hidx : ∀ r ∈ (erdos1011StructuredRowsWithFams 9 erdos1011N41S9L7Model17Edges erdos1011N41S9L7Model17Fams 41 511 41 [] [] 15 15), ∀ p ∈ r.coeffs, p.1 < 256) :
    False :=
  erdos1011_structured_infeasible_of_check 8 [(220, true, 1), (242, false, 1), (243, false, 55), (244, false, 1), (245, false, 110), (246, false, 1), (248, true, 1), (250, true, 1), (251, true, 1), (252, true, 1), (259, true, 1), (261, true, 1), (265, true, 1), (266, true, 1), (271, true, 1), (272, true, 1), (273, true, 1), (274, true, 1), (278, true, 1), (279, true, 1), (280, true, 1), (282, true, 1), (287, true, 1), (292, true, 1), (296, true, 1), (297, true, 1), (298, true, 1), (300, true, 1), (301, true, 1), (302, true, 1), (303, false, 1), (347, true, 1), (389, true, 2)] [(1, false, 1), (5, false, 1), (6, false, 1), (7, false, 1), (8, false, 1), (9, false, 1), (10, false, 1), (12, false, 1), (14, false, 1), (15, false, 1), (16, false, 1), (19, false, 1), (20, false, 1), (22, false, 1), (27, false, 1), (28, false, 1), (29, false, 1), (33, false, 1), (35, false, 1), (36, false, 1), (37, false, 1), (38, false, 1), (40, false, 1), (41, false, 1), (43, false, 1), (45, false, 1), (47, false, 1), (51, false, 1), (111, false, 2), (113, true, 1), (115, false, 1), (116, false, 2), (117, false, 1), (118, false, 1), (119, false, 1), (122, false, 1), (123, true, 1), (126, false, 1), (130, false, 1), (134, true, 1), (135, true, 1), (136, true, 2), (137, false, 1), (142, true, 1), (145, false, 1), (147, false, 1), (150, false, 1), (160, true, 1), (164, true, 1)] erdos1011N41S9L7Model17_U_eq erdos1011N41S9L7Model17_Data_eq erdos1011N41S9L7Model17_M_eq (by decide +kernel) x hrows hbounds hidx
#print axioms erdos1011N41S9L7StructuredM17_case0_leaf0_infeasible
