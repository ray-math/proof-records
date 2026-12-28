import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Exact reuse of a previous multiplier vector. Tightened budget independently kernel-checked. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_replay_s10l5a5e21x0_R239J225t2_sparse : List Erdos1011Row :=
  [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (8, (1 : Int)), (38, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (25, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(16, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(17, (1 : Int)), (27, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(37, (1 : Int)), (47, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(18, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (376, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(24, (1 : Int)), (632, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (872, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(886, (1 : Int)), (14, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(374, (2 : Int)), (376, (2 : Int)), (581, (2 : Int)), (596, (2 : Int)), (630, (2 : Int)), (632, (2 : Int)), (837, (2 : Int)), (852, (2 : Int)), (870, (2 : Int)), (872, (2 : Int)), (876, (2 : Int)), (886, (4 : Int)), (888, (4 : Int)), (965, (2 : Int)), (980, (2 : Int)), (1029, (2 : Int)), (1044, (2 : Int)), (1061, (2 : Int)), (1076, (2 : Int)), (1092, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-12 : Int)⟩,
    ⟨[(374, (2 : Int)), (376, (2 : Int)), (630, (2 : Int)), (632, (2 : Int)), (870, (2 : Int)), (872, (2 : Int)), (876, (2 : Int)), (886, (4 : Int)), (888, (4 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-26 : Int)⟩,
    ⟨[(5, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_replay_s10l5a5e21x0_R239J225t2_sparse_eq : erdos1011LP_n41_replay_s10l5a5e21x0_R239J225t2_sparse = erdos1011LPSelectRows (erdos1011LPRows 10 5 5 71 21 0 239 225 2) [0, 19, 36, 38, 39, 40, 85, 86, 87, 549, 550, 554, 1025, 1068, 1069, 1096, 1098, 1565, 1571, 1612, 1614, 1624, 1628, 1639, 1659, 1660, 1661, 1662, 1664, 1665, 1668, 1672, 1875, 1920, 2028, 2032, 2074, 2077, 2095, 2137, 2144, 2148, 2244, 2246, 2383, 2384, 2385, 2386, 2387, 2388, 2389] := by
  decide +kernel

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_replay_s10l5a5e21x0_R239J225t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 225 2 ++ [], r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 225 2 ++ [], ∀ p ∈ r.coeffs, p.1 < 4096) : False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_replay_s10l5a5e21x0_R239J225t2_sparse)
    (cert := [(0, true, 110), (1, true, 110), (2, true, 110), (3, true, 110), (4, true, 110), (5, true, 110), (6, true, 110), (7, true, 110), (8, true, 110), (9, true, 88), (10, true, 22), (11, true, 110), (12, true, 70), (13, true, 40), (14, true, 30), (15, true, 110), (16, true, 110), (17, true, 50), (18, true, 20), (19, true, 40), (20, true, 30), (21, true, 110), (22, true, 110), (23, true, 110), (24, true, 22), (25, true, 132), (26, true, 44), (27, true, 22), (28, true, 22), (29, true, 22), (30, true, 110), (31, true, 110), (32, true, 70), (33, true, 70), (34, true, 60), (35, true, 10), (36, true, 50), (37, true, 20), (38, true, 70), (39, true, 70), (40, true, 60), (41, true, 10), (42, true, 35), (43, true, 20), (44, true, 110), (45, true, 110), (46, true, 110), (47, true, 110), (48, true, 110), (49, true, 110), (50, true, 110)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_replay_s10l5a5e21x0_R239J225t2_sparse_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_replay_s10l5a5e21x0_R239J225t2_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 225 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 225 2, ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_n41_replay_s10l5a5e21x0_R239J225t2_leaf0 x ?_ hbounds ?_
  · simpa only [List.append_nil] using hrows
  · simpa only [List.append_nil] using hidx

#print axioms erdos1011_lp_n41_replay_s10l5a5e21x0_R239J225t2_infeasible

end ProofLab.Erdos1011N41
