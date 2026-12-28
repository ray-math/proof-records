import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Exact reuse of a previous multiplier vector. Tightened budget independently kernel-checked. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_replay_s10l7a5e21x0_R431J393t2_sparse : List Erdos1011Row :=
  [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int)), (5, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(5, (1 : Int)), (9, (1 : Int)), (59, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (25, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(17, (1 : Int)), (27, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(18, (1 : Int)), (28, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(35, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (58, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(57, (1 : Int)), (67, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(58, (1 : Int)), (68, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(57, (1 : Int)), (59, (1 : Int)), (79, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int)), (4, (1 : Int)), (5, (1 : Int)), (6, (1 : Int)), (7, (1 : Int)), (8, (1 : Int)), (9, (1 : Int)), (13, (1 : Int)), (14, (1 : Int)), (15, (1 : Int)), (16, (1 : Int)), (17, (1 : Int)), (18, (1 : Int)), (19, (1 : Int)), (24, (1 : Int)), (25, (1 : Int)), (26, (1 : Int)), (27, (1 : Int)), (28, (1 : Int)), (29, (1 : Int)), (35, (1 : Int)), (36, (1 : Int)), (37, (1 : Int)), (38, (1 : Int)), (39, (1 : Int)), (46, (1 : Int)), (47, (1 : Int)), (48, (1 : Int)), (49, (1 : Int)), (57, (1 : Int)), (58, (1 : Int)), (59, (1 : Int)), (67, (1 : Int)), (68, (1 : Int)), (69, (1 : Int)), (78, (1 : Int)), (79, (1 : Int)), (89, (1 : Int))], none, some (14 : Int)⟩,
    ⟨[(16, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (184, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (632, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (680, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(694, (1 : Int)), (14, (-1 : Int)), (16, (-1 : Int)), (19, (-1 : Int)), (46, (-1 : Int)), (49, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(696, (1 : Int)), (24, (-1 : Int)), (26, (-1 : Int)), (29, (-1 : Int)), (46, (-1 : Int)), (49, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(24, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(182, (2 : Int)), (184, (2 : Int)), (630, (2 : Int)), (632, (2 : Int)), (678, (2 : Int)), (680, (2 : Int)), (694, (4 : Int)), (696, (4 : Int)), (1005, (2 : Int)), (1013, (2 : Int)), (1068, (2 : Int)), (1076, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-24 : Int)⟩,
    ⟨[(3, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_replay_s10l7a5e21x0_R431J393t2_sparse_eq : erdos1011LP_n41_replay_s10l7a5e21x0_R431J393t2_sparse = erdos1011LPSelectRows (erdos1011LPRows 10 7 5 71 21 0 431 393 2) [0, 21, 29, 36, 38, 40, 41, 85, 102, 110, 111, 114, 127, 185, 190, 664, 670, 722, 724, 742, 745, 746, 747, 748, 749, 750, 751, 752, 754, 1213, 1216, 1219, 1239, 1243, 1244, 1352, 1355, 1367, 1368, 1371, 1465, 1604, 1605, 1606, 1607, 1608, 1609, 1610] := by
  decide +kernel

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_replay_s10l7a5e21x0_R431J393t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 431 393 2 ++ [], r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 431 393 2 ++ [], ∀ p ∈ r.coeffs, p.1 < 4096) : False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_replay_s10l7a5e21x0_R431J393t2_sparse)
    (cert := [(0, true, 40), (1, true, 20), (2, true, 20), (3, true, 40), (4, true, 40), (5, true, 40), (6, true, 40), (7, true, 40), (8, true, 30), (9, true, 20), (10, true, 10), (11, true, 20), (12, true, 30), (13, true, 70), (14, true, 70), (15, true, 70), (16, true, 70), (17, true, 70), (18, true, 70), (19, true, 30), (20, true, 70), (21, true, 38), (22, true, 24), (23, true, 38), (24, true, 38), (25, true, 78), (26, true, 8), (27, true, 78), (28, true, 14), (29, true, 20), (30, true, 10), (31, true, 40), (32, true, 20), (33, true, 40), (34, true, 10), (35, true, 40), (36, true, 30), (37, true, 20), (38, true, 30), (39, true, 20), (40, true, 35), (41, true, 40), (42, true, 40), (43, true, 40), (44, true, 40), (45, true, 40), (46, true, 40), (47, true, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_replay_s10l7a5e21x0_R431J393t2_sparse_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_replay_s10l7a5e21x0_R431J393t2_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 431 393 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 431 393 2, ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_n41_replay_s10l7a5e21x0_R431J393t2_leaf0 x ?_ hbounds ?_
  · simpa only [List.append_nil] using hrows
  · simpa only [List.append_nil] using hidx

#print axioms erdos1011_lp_n41_replay_s10l7a5e21x0_R431J393t2_infeasible

end ProofLab.Erdos1011N41
