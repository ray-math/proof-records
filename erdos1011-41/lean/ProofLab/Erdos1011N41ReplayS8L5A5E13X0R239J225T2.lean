import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Exact reuse of a previous multiplier vector. Tightened budget independently kernel-checked. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_replay_s8l5a5e13x0_R239J225t2_sparse : List Erdos1011Row :=
  [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int)), (4, (1 : Int)), (5, (1 : Int)), (6, (1 : Int)), (7, (1 : Int)), (13, (1 : Int)), (14, (1 : Int)), (15, (1 : Int)), (16, (1 : Int)), (17, (1 : Int)), (24, (1 : Int)), (25, (1 : Int)), (26, (1 : Int)), (27, (1 : Int)), (35, (1 : Int)), (36, (1 : Int)), (37, (1 : Int)), (45, (1 : Int)), (46, (1 : Int)), (47, (1 : Int)), (56, (1 : Int)), (57, (1 : Int)), (67, (1 : Int))], none, some (8 : Int)⟩,
    ⟨[(13, (1 : Int)), (110, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (118, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(24, (1 : Int)), (120, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(102, (2 : Int)), (104, (2 : Int)), (108, (2 : Int)), (110, (4 : Int)), (118, (4 : Int)), (120, (4 : Int)), (329, (2 : Int)), (333, (2 : Int)), (334, (2 : Int)), (342, (2 : Int)), (344, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (67, (-2 : Int))], none, some (-12 : Int)⟩,
    ⟨[(5, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_replay_s8l5a5e13x0_R239J225t2_sparse_eq : erdos1011LP_n41_replay_s8l5a5e13x0_R239J225t2_sparse = erdos1011LPSelectRows (erdos1011LPRows 8 5 5 39 13 0 239 225 2) [0, 56, 66, 69, 71, 366, 367, 368, 380, 384, 385, 392, 394, 395, 397, 410, 411, 414, 422, 424, 425, 426, 438, 661, 662, 663, 664, 665, 666, 667] := by
  decide +kernel

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_replay_s8l5a5e13x0_R239J225t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 225 2 ++ [], r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 225 2 ++ [], ∀ p ∈ r.coeffs, p.1 < 4096) : False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_replay_s8l5a5e13x0_R239J225t2_sparse)
    (cert := [(0, true, 10), (1, true, 16), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 6), (7, true, 10), (8, true, 10), (9, true, 6), (10, true, 10), (11, true, 2), (12, true, 10), (13, true, 4), (14, true, 10), (15, true, 8), (16, true, 10), (17, true, 8), (18, true, 4), (19, true, 10), (20, true, 2), (21, true, 10), (22, true, 13), (23, true, 10), (24, true, 10), (25, true, 10), (26, true, 10), (27, true, 10), (28, true, 10), (29, true, 10)])
    (bcert := [(102, false, 26), (104, false, 26), (108, false, 26), (110, false, 42), (118, false, 42), (120, false, 42)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_replay_s8l5a5e13x0_R239J225t2_sparse_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_replay_s8l5a5e13x0_R239J225t2_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 225 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 225 2, ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_n41_replay_s8l5a5e13x0_R239J225t2_leaf0 x ?_ hbounds ?_
  · simpa only [List.append_nil] using hrows
  · simpa only [List.append_nil] using hidx

#print axioms erdos1011_lp_n41_replay_s8l5a5e13x0_R239J225t2_infeasible

end ProofLab.Erdos1011N41
