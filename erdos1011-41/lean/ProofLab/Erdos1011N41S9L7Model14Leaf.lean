import ProofLab.Erdos1011N41S9L7Model14Defs
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

set_option maxRecDepth 65536 in
/-- 모델 14 (n41S9L7Model14, e=15) 케이스 0 (enum): t=41, S=511, W'=41, F'=[], exc=[], caps=(15,15). -/
theorem erdos1011N41S9L7StructuredM14_case0_leaf0_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ (erdos1011StructuredRowsWithFams 9 erdos1011N41S9L7Model14Edges erdos1011N41S9L7Model14Fams 41 511 41 [] [] 15 15), r.Satisfies x)
    (hbounds : ∀ j, j < (erdos1011StructuredUb 9 erdos1011N41S9L7Model14Edges 41 511 41 []).length →
      0 ≤ x j ∧ x j ≤ ((erdos1011StructuredUb 9 erdos1011N41S9L7Model14Edges 41 511 41 [])[j]?.getD 0 : Int))
    (hidx : ∀ r ∈ (erdos1011StructuredRowsWithFams 9 erdos1011N41S9L7Model14Edges erdos1011N41S9L7Model14Fams 41 511 41 [] [] 15 15), ∀ p ∈ r.coeffs, p.1 < 256) :
    False :=
  erdos1011_structured_infeasible_of_check 8 [(220, true, 1), (242, false, 1), (243, false, 55), (244, false, 1), (245, false, 110), (246, false, 1), (248, false, 1), (250, true, 1), (251, true, 1), (252, true, 1), (253, true, 1), (255, true, 1), (256, true, 1), (257, true, 1), (258, true, 1), (259, true, 1), (265, true, 1), (266, true, 1), (267, true, 1), (268, true, 1), (269, true, 1), (270, true, 1), (274, true, 1), (276, true, 1), (277, true, 1), (278, true, 1), (288, true, 1), (299, true, 1), (301, true, 1), (302, true, 1), (303, true, 1), (305, false, 1), (393, true, 1), (415, true, 2)] [(4, false, 1), (10, false, 1), (11, false, 1), (12, false, 1), (13, false, 1), (14, false, 1), (21, false, 1), (22, false, 1), (23, false, 1), (25, false, 1), (29, false, 1), (30, false, 1), (31, false, 1), (32, false, 1), (33, false, 1), (34, false, 1), (35, false, 1), (36, false, 1), (37, false, 1), (39, false, 1), (41, false, 1), (46, false, 1), (47, false, 1), (48, false, 1), (50, false, 1), (113, true, 1), (117, true, 1), (118, true, 1), (119, true, 2), (120, false, 1), (122, false, 1), (128, true, 1), (130, true, 1), (131, false, 1), (138, true, 1), (140, false, 2), (141, false, 1), (142, false, 1), (144, false, 1), (145, false, 1), (149, false, 1), (151, false, 1), (155, true, 1), (156, false, 1), (163, true, 1)] erdos1011N41S9L7Model14_U_eq erdos1011N41S9L7Model14_Data_eq erdos1011N41S9L7Model14_M_eq (by decide +kernel) x hrows hbounds hidx
#print axioms erdos1011N41S9L7StructuredM14_case0_leaf0_infeasible
