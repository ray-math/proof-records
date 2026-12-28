import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Tree35
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows, ∀ p ∈ r.coeffs, p.1 < 4096) : False :=
  erdos1011_lp_n41_cond_s9a5l5_R511J229t1_node286 x hrows hbounds hidx

#print axioms erdos1011_lp_n41_cond_s9a5l5_R511J229t1_infeasible
end ProofLab.Erdos1011N41
