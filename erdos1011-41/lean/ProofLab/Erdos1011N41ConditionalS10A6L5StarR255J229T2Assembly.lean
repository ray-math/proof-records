import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Tree113
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096) : False :=
  erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node904 x hrows hbounds hidx

#print axioms erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_infeasible
end ProofLab.Erdos1011N41
