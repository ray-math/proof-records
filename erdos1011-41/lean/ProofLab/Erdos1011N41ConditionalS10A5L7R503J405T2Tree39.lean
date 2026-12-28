import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Tree11
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Tree23
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Tree38
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node312 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 516)
    (hpath1 : 1 ≤ x 520)
    (hpath2 : 1 ≤ x 548)
    (hpath3 : 1 ≤ x 552)
    : False := by
  by_cases hsplit : x 564 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node186 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 564 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node311 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node313 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 516)
    (hpath1 : 1 ≤ x 520)
    (hpath2 : 1 ≤ x 548)
    : False := by
  by_cases hsplit : x 552 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node185 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 552 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node312 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node314 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 516)
    (hpath1 : 1 ≤ x 520)
    : False := by
  by_cases hsplit : x 548 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node184 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 548 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node313 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node315 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 516)
    : False := by
  by_cases hsplit : x 520 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node91 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 520 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node314 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node316 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 516 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node90 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 516 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node315 x hrows hbounds hidx hr

end ProofLab.Erdos1011N41
