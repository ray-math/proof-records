import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Tree39
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096) : False :=
  erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node316 x hrows hbounds hidx

#print axioms erdos1011_lp_n41_cond_s10a5l7_R503J405t2_infeasible
end ProofLab.Erdos1011N41
