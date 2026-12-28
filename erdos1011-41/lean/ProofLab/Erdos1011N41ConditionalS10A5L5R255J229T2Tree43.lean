import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Tree4
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Tree42
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node344 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 549 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node36 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 549 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node343 x hrows hbounds hidx hr

end ProofLab.Erdos1011N41
