import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Exact reuse of a previous multiplier vector. Tightened budget independently kernel-checked. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_replay_s8l5a5e13x0_R231J101t2_sparse : List Erdos1011Row :=
  [⟨[(1132, (1 : Int)), (1133, (1 : Int)), (1134, (1 : Int)), (1140, (1 : Int)), (1142, (1 : Int)), (1144, (1 : Int)), (1164, (1 : Int)), (1165, (1 : Int)), (1166, (1 : Int)), (1172, (1 : Int)), (1174, (1 : Int)), (1176, (1 : Int)), (1196, (1 : Int)), (1197, (1 : Int)), (1198, (1 : Int)), (1204, (1 : Int)), (1206, (1 : Int)), (1208, (1 : Int)), (1228, (1 : Int)), (1229, (1 : Int)), (1230, (1 : Int)), (1236, (1 : Int)), (1238, (1 : Int)), (1240, (1 : Int)), (1260, (1 : Int)), (1261, (1 : Int)), (1262, (1 : Int)), (1268, (1 : Int)), (1270, (1 : Int)), (1272, (1 : Int)), (1292, (1 : Int)), (1293, (1 : Int)), (1294, (1 : Int)), (1300, (1 : Int)), (1302, (1 : Int)), (1304, (1 : Int)), (1324, (1 : Int)), (1325, (1 : Int)), (1326, (1 : Int)), (1332, (1 : Int)), (1334, (1 : Int)), (1336, (1 : Int)), (1356, (1 : Int)), (1357, (1 : Int)), (1358, (1 : Int)), (1364, (1 : Int)), (1366, (1 : Int)), (1368, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1132, (-1 : Int)), (1133, (-1 : Int)), (1134, (-1 : Int)), (1164, (-1 : Int)), (1165, (-1 : Int)), (1166, (-1 : Int)), (1196, (-1 : Int)), (1197, (-1 : Int)), (1198, (-1 : Int)), (1228, (-1 : Int)), (1229, (-1 : Int)), (1230, (-1 : Int)), (1260, (-1 : Int)), (1261, (-1 : Int)), (1262, (-1 : Int)), (1292, (-1 : Int)), (1293, (-1 : Int)), (1294, (-1 : Int)), (1324, (-1 : Int)), (1325, (-1 : Int)), (1326, (-1 : Int)), (1356, (-1 : Int)), (1357, (-1 : Int)), (1358, (-1 : Int))], none, some (-1 : Int)⟩,
    ⟨[(1140, (-1 : Int)), (1142, (-1 : Int)), (1144, (-1 : Int)), (1172, (-1 : Int)), (1174, (-1 : Int)), (1176, (-1 : Int)), (1204, (-1 : Int)), (1206, (-1 : Int)), (1208, (-1 : Int)), (1236, (-1 : Int)), (1238, (-1 : Int)), (1240, (-1 : Int)), (1268, (-1 : Int)), (1270, (-1 : Int)), (1272, (-1 : Int)), (1300, (-1 : Int)), (1302, (-1 : Int)), (1304, (-1 : Int)), (1332, (-1 : Int)), (1334, (-1 : Int)), (1336, (-1 : Int)), (1364, (-1 : Int)), (1366, (-1 : Int)), (1368, (-1 : Int))], none, some (-1 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_replay_s8l5a5e13x0_R231J101t2_sparse_eq : erdos1011LP_n41_replay_s8l5a5e13x0_R231J101t2_sparse = erdos1011LPSelectRows (erdos1011LPRows 8 5 5 39 13 0 231 101 2) [803, 852, 853] := by
  decide +kernel

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_replay_s8l5a5e13x0_R231J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 231 101 2 ++ [], r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 231 101 2 ++ [], ∀ p ∈ r.coeffs, p.1 < 4096) : False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_replay_s8l5a5e13x0_R231J101t2_sparse)
    (cert := [(0, true, 1), (1, true, 1), (2, true, 1)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_replay_s8l5a5e13x0_R231J101t2_sparse_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_replay_s8l5a5e13x0_R231J101t2_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 231 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 231 101 2, ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_n41_replay_s8l5a5e13x0_R231J101t2_leaf0 x ?_ hbounds ?_
  · simpa only [List.append_nil] using hrows
  · simpa only [List.append_nil] using hidx

#print axioms erdos1011_lp_n41_replay_s8l5a5e13x0_R231J101t2_infeasible

end ProofLab.Erdos1011N41
