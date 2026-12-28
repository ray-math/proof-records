import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Tree27
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096) : False :=
  erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node216 x hrows hbounds hidx

#print axioms erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_infeasible
end ProofLab.Erdos1011N41
