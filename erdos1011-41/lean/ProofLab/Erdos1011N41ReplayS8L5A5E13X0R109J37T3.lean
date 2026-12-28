import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Exact reuse of a previous multiplier vector. Tightened budget independently kernel-checked. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_replay_s8l5a5e13x0_R109J37t3_sparse : List Erdos1011Row :=
  [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (4, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(5, (1 : Int)), (6, (1 : Int)), (56, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (36, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int)), (4, (1 : Int)), (5, (1 : Int)), (6, (1 : Int)), (7, (1 : Int)), (13, (1 : Int)), (14, (1 : Int)), (15, (1 : Int)), (16, (1 : Int)), (17, (1 : Int)), (24, (1 : Int)), (25, (1 : Int)), (26, (1 : Int)), (27, (1 : Int)), (35, (1 : Int)), (36, (1 : Int)), (37, (1 : Int)), (45, (1 : Int)), (46, (1 : Int)), (47, (1 : Int)), (56, (1 : Int)), (57, (1 : Int)), (67, (1 : Int))], none, some (8 : Int)⟩,
    ⟨[(14, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int)), (238, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (238, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (280, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (280, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (294, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (294, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (308, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(182, (2 : Int)), (238, (2 : Int)), (265, (2 : Int)), (278, (2 : Int)), (280, (2 : Int)), (294, (2 : Int)), (308, (2 : Int)), (310, (4 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (67, (-2 : Int))], none, some (-14 : Int)⟩,
    ⟨[(25, (1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_replay_s8l5a5e13x0_R109J37t3_sparse_eq : erdos1011LP_n41_replay_s8l5a5e13x0_R109J37t3_sparse = erdos1011LPSelectRows (erdos1011LPRows 8 5 5 39 13 0 109 37 3) [0, 11, 18, 21, 36, 38, 46, 56, 127, 209, 211, 239, 241, 267, 271, 275, 278, 286, 287, 319, 324, 327, 328, 520, 663] := by
  decide +kernel

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_replay_s8l5a5e13x0_R109J37t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 109 37 3 ++ [], r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 109 37 3 ++ [], ∀ p ∈ r.coeffs, p.1 < 4096) : False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_replay_s8l5a5e13x0_R109J37t3_sparse)
    (cert := [(0, true, 3), (1, true, 3), (2, true, 3), (3, true, 2), (4, true, 3), (5, true, 3), (6, true, 3), (7, true, 1), (8, true, 3), (9, true, 1), (10, true, 3), (11, true, 3), (12, true, 1), (13, true, 3), (14, true, 1), (15, true, 2), (16, true, 2), (17, true, 1), (18, true, 3), (19, true, 3), (20, true, 2), (21, true, 3), (22, true, 3), (23, true, 2), (24, true, 3)])
    (bcert := [(182, false, 1), (308, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_replay_s8l5a5e13x0_R109J37t3_sparse_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_replay_s8l5a5e13x0_R109J37t3_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 109 37 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 109 37 3, ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_n41_replay_s8l5a5e13x0_R109J37t3_leaf0 x ?_ hbounds ?_
  · simpa only [List.append_nil] using hrows
  · simpa only [List.append_nil] using hidx

#print axioms erdos1011_lp_n41_replay_s8l5a5e13x0_R109J37t3_infeasible

end ProofLab.Erdos1011N41
