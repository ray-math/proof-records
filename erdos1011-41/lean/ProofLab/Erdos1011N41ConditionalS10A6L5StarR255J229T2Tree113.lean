import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Tree112
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Tree96
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node904 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 630 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node770 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 630 := by omega
    exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node903 x hrows hbounds hidx hr

end ProofLab.Erdos1011N41
