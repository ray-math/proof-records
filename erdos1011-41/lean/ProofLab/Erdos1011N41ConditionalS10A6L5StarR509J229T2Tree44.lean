import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Tree43
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R509J229t2_node352 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 644 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l5star_R509J229t2_node350 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 644 := by omega
    exact erdos1011_lp_n41_cond_s10a6l5star_R509J229t2_node351 x hrows hbounds hidx hr

end ProofLab.Erdos1011N41
