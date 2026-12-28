import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Tree26
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Tree4
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node216 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 520 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node36 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 520 := by omega
    exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node215 x hrows hbounds hidx hr

end ProofLab.Erdos1011N41
