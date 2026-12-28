import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Tree19
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Tree27
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Tree30
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_node248 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E10Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E10Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 630)
    (hpath1 : 1 ≤ x 628)
    : False := by
  by_cases hsplit : x 621 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_node222 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 621 := by omega
    exact erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_node247 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_node249 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E10Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E10Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 630)
    : False := by
  by_cases hsplit : x 628 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_node221 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 628 := by omega
    exact erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_node248 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_node250 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E10Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E10Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 630 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_node156 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 630 := by omega
    exact erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_node249 x hrows hbounds hidx hr

end ProofLab.Erdos1011N41
