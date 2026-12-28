import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Tree20
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Rows
namespace ProofLab.Erdos1011N41
theorem erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR1013Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR1013Rows, ∀ p ∈ r.coeffs, p.1 < 4096) : False :=
  erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node164 x hrows hbounds hidx

#print axioms erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_infeasible
end ProofLab.Erdos1011N41
