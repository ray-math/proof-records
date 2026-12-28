import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Exact reuse of a previous multiplier vector. Tightened budget independently kernel-checked. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_replay_s8l5a5e13x0_R111J97t3_sparse : List Erdos1011Row :=
  [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (7, (1 : Int)), (37, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (25, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(16, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(14, (1 : Int)), (118, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(24, (1 : Int)), (120, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (230, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (232, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (236, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(24, (1 : Int)), (248, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (248, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (248, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (325, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (340, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(118, (1 : Int)), (120, (1 : Int)), (230, (1 : Int)), (232, (1 : Int)), (236, (1 : Int)), (246, (3 : Int)), (248, (3 : Int)), (325, (2 : Int)), (329, (1 : Int)), (333, (1 : Int)), (340, (2 : Int)), (342, (1 : Int)), (344, (1 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (67, (-2 : Int))], none, some (-10 : Int)⟩,
    ⟨[(5, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_replay_s8l5a5e13x0_R111J97t3_sparse_eq : erdos1011LP_n41_replay_s8l5a5e13x0_R111J97t3_sparse = erdos1011LPSelectRows (erdos1011LPRows 8 5 5 39 13 0 111 97 3) [0, 14, 21, 23, 24, 46, 47, 69, 71, 195, 197, 203, 215, 216, 217, 219, 220, 221, 345, 365, 380, 407, 410, 421, 499, 661, 662, 663, 664] := by
  decide +kernel

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_replay_s8l5a5e13x0_R111J97t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 97 3 ++ [], r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 97 3 ++ [], ∀ p ∈ r.coeffs, p.1 < 4096) : False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_replay_s8l5a5e13x0_R111J97t3_sparse)
    (cert := [(0, true, 2), (1, true, 1), (2, true, 2), (3, true, 1), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 1), (8, true, 1), (9, true, 1), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 1), (18, true, 2), (19, true, 1), (20, true, 1), (21, true, 2), (22, true, 1), (23, true, 1), (24, true, 1), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_replay_s8l5a5e13x0_R111J97t3_sparse_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_replay_s8l5a5e13x0_R111J97t3_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 97 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 97 3, ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_n41_replay_s8l5a5e13x0_R111J97t3_leaf0 x ?_ hbounds ?_
  · simpa only [List.append_nil] using hrows
  · simpa only [List.append_nil] using hidx

#print axioms erdos1011_lp_n41_replay_s8l5a5e13x0_R111J97t3_infeasible

end ProofLab.Erdos1011N41
