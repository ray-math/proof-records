import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Tree2
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Tree45
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node368 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 516 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node16 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 516 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node367 x hrows hbounds hidx hr

end ProofLab.Erdos1011N41
