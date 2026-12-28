import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Tree46
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Rows
namespace ProofLab.Erdos1011N41
theorem erdos1011_lp_n41_cond_s10a5l5_R509J229t2_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509Rows, ∀ p ∈ r.coeffs, p.1 < 4096) : False :=
  erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node368 x hrows hbounds hidx

#print axioms erdos1011_lp_n41_cond_s10a5l5_R509J229t2_infeasible
end ProofLab.Erdos1011N41
