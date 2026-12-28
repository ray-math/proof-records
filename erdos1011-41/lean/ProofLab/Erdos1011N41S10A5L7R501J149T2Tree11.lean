import ProofLab.Erdos1011N41S10A5L7R501J149T2Tree1
import ProofLab.Erdos1011N41S10A5L7R501J149T2Tree10
import ProofLab.Erdos1011N41S10A5L7R501J149T2Tree2
import ProofLab.Erdos1011N41S10A5L7R501J149T2Tree6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t2_node88 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 524)
    (hpath1 : 1 ≤ x 526)
    (hpath2 : 1 ≤ x 548)
    (hpath3 : 1 ≤ x 932)
    : False := by
  by_cases hsplit : x 613 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R501J149t2_node80 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 613 := by omega
    exact erdos1011_lp_n41_s10a5l7_R501J149t2_node87 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t2_node89 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 524)
    (hpath1 : 1 ≤ x 526)
    (hpath2 : 1 ≤ x 548)
    : False := by
  by_cases hsplit : x 932 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R501J149t2_node51 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 932 := by omega
    exact erdos1011_lp_n41_s10a5l7_R501J149t2_node88 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t2_node90 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 524)
    (hpath1 : 1 ≤ x 526)
    : False := by
  by_cases hsplit : x 548 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R501J149t2_node20 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 548 := by omega
    exact erdos1011_lp_n41_s10a5l7_R501J149t2_node89 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t2_node91 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 524)
    : False := by
  by_cases hsplit : x 526 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R501J149t2_node13 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 526 := by omega
    exact erdos1011_lp_n41_s10a5l7_R501J149t2_node90 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t2_node92 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 524 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R501J149t2_node12 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 524 := by omega
    exact erdos1011_lp_n41_s10a5l7_R501J149t2_node91 x hrows hbounds hidx hr


end ProofLab.Erdos1011N41
