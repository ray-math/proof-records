import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Tree13
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Tree14
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Tree16
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Tree18
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Tree19
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node160 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR1013Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR1013Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 436)
    (hpath1 : 1 ≤ x 613)
    (hpath2 : 1 ≤ x 616)
    (hpath3 : 1 ≤ x 628)
    : False := by
  by_cases hsplit : x 516 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node154 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 516 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node159 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node161 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR1013Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR1013Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 436)
    (hpath1 : 1 ≤ x 613)
    (hpath2 : 1 ≤ x 616)
    : False := by
  by_cases hsplit : x 628 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node147 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 628 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node160 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node162 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR1013Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR1013Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 436)
    (hpath1 : 1 ≤ x 613)
    : False := by
  by_cases hsplit : x 616 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node134 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 616 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node161 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node163 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR1013Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR1013Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 436)
    : False := by
  by_cases hsplit : x 613 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node115 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 613 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node162 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node164 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR1013Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR1013Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 436 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node104 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 436 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node163 x hrows hbounds hidx hr

end ProofLab.Erdos1011N41
