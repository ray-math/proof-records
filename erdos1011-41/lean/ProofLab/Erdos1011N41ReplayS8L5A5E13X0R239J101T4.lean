import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Exact reuse of a previous multiplier vector. Tightened budget independently kernel-checked. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_replay_s8l5a5e13x0_R239J101t4_sparse : List Erdos1011Row :=
  [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int)), (16, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(3, (1 : Int)), (7, (1 : Int)), (37, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (25, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int)), (15, (1 : Int)), (35, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int)), (4, (1 : Int)), (5, (1 : Int)), (6, (1 : Int)), (7, (1 : Int)), (13, (1 : Int)), (14, (1 : Int)), (15, (1 : Int)), (16, (1 : Int)), (17, (1 : Int)), (24, (1 : Int)), (25, (1 : Int)), (26, (1 : Int)), (27, (1 : Int)), (35, (1 : Int)), (36, (1 : Int)), (37, (1 : Int)), (45, (1 : Int)), (46, (1 : Int)), (47, (1 : Int)), (56, (1 : Int)), (57, (1 : Int)), (67, (1 : Int))], none, some (8 : Int)⟩,
    ⟨[(14, (1 : Int)), (118, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (201, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int)), (201, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (216, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (216, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int)), (216, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (244, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(118, (2 : Int)), (201, (2 : Int)), (216, (2 : Int)), (244, (2 : Int)), (246, (2 : Int)), (329, (2 : Int)), (344, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (67, (-2 : Int))], none, some (-14 : Int)⟩,
    ⟨[(5, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_replay_s8l5a5e13x0_R239J101t4_sparse_eq : erdos1011LP_n41_replay_s8l5a5e13x0_R239J101t4_sparse = erdos1011LPSelectRows (erdos1011LPRows 8 5 5 39 13 0 239 101 4) [0, 4, 14, 21, 23, 27, 36, 46, 47, 56, 69, 153, 154, 186, 188, 190, 213, 216, 368, 370, 423, 429, 478, 662, 667] := by
  decide +kernel

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_replay_s8l5a5e13x0_R239J101t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 4 ++ [], r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 4 ++ [], ∀ p ∈ r.coeffs, p.1 < 4096) : False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_replay_s8l5a5e13x0_R239J101t4_sparse)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 4), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 4), (7, true, 2), (8, true, 4), (9, true, 2), (10, true, 4), (11, true, 4), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 4), (17, true, 4), (18, true, 2), (19, true, 4), (20, true, 2), (21, true, 4), (22, true, 3), (23, true, 4), (24, true, 4)])
    (bcert := [(118, false, 2), (244, false, 2), (246, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_replay_s8l5a5e13x0_R239J101t4_sparse_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_replay_s8l5a5e13x0_R239J101t4_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 4, ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_n41_replay_s8l5a5e13x0_R239J101t4_leaf0 x ?_ hbounds ?_
  · simpa only [List.append_nil] using hrows
  · simpa only [List.append_nil] using hidx

#print axioms erdos1011_lp_n41_replay_s8l5a5e13x0_R239J101t4_infeasible

end ProofLab.Erdos1011N41
