import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Tree31
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
theorem erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E10Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E10Rows, ∀ p ∈ r.coeffs, p.1 < 4096) : False :=
  erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_node250 x hrows hbounds hidx

#print axioms erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_infeasible
end ProofLab.Erdos1011N41
