import ProofLab.Erdos1011N41S10A5L7R247J149T3Tree59
import ProofLab.Erdos1011N41S10A5L7R247J149T3Tree60

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_node488 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 678)
    (hpath1 : x 646 ≤ 0)
    (hpath2 : 1 ≤ x 676)
    (hpath3 : 1 ≤ x 648)
    (hpath4 : 1 ≤ x 869)
    (hpath5 : 1 ≤ x 872)
    (hpath6 : 1 ≤ x 873)
    (hpath7 : 1 ≤ x 884)
    (hpath8 : 1 ≤ x 885)
    (hpath9 : 1 ≤ x 888)
    (hpath10 : 1 ≤ x 889)
    : False := by
  by_cases hsplit : x 613 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R247J149t3_node486 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hsplit
  · have hr : 1 ≤ x 613 := by omega
    exact erdos1011_lp_n41_s10a5l7_R247J149t3_node487 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_node489 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 678)
    (hpath1 : x 646 ≤ 0)
    (hpath2 : 1 ≤ x 676)
    (hpath3 : 1 ≤ x 648)
    (hpath4 : 1 ≤ x 869)
    (hpath5 : 1 ≤ x 872)
    (hpath6 : 1 ≤ x 873)
    (hpath7 : 1 ≤ x 884)
    (hpath8 : 1 ≤ x 885)
    (hpath9 : 1 ≤ x 888)
    : False := by
  by_cases hsplit : x 889 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R247J149t3_node485 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hsplit
  · have hr : 1 ≤ x 889 := by omega
    exact erdos1011_lp_n41_s10a5l7_R247J149t3_node488 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_node490 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 678)
    (hpath1 : x 646 ≤ 0)
    (hpath2 : 1 ≤ x 676)
    (hpath3 : 1 ≤ x 648)
    (hpath4 : 1 ≤ x 869)
    (hpath5 : 1 ≤ x 872)
    (hpath6 : 1 ≤ x 873)
    (hpath7 : 1 ≤ x 884)
    (hpath8 : 1 ≤ x 885)
    : False := by
  by_cases hsplit : x 888 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R247J149t3_node484 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hsplit
  · have hr : 1 ≤ x 888 := by omega
    exact erdos1011_lp_n41_s10a5l7_R247J149t3_node489 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_node491 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 678)
    (hpath1 : x 646 ≤ 0)
    (hpath2 : 1 ≤ x 676)
    (hpath3 : 1 ≤ x 648)
    (hpath4 : 1 ≤ x 869)
    (hpath5 : 1 ≤ x 872)
    (hpath6 : 1 ≤ x 873)
    (hpath7 : 1 ≤ x 884)
    : False := by
  by_cases hsplit : x 885 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R247J149t3_node483 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hsplit
  · have hr : 1 ≤ x 885 := by omega
    exact erdos1011_lp_n41_s10a5l7_R247J149t3_node490 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_node492 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 678)
    (hpath1 : x 646 ≤ 0)
    (hpath2 : 1 ≤ x 676)
    (hpath3 : 1 ≤ x 648)
    (hpath4 : 1 ≤ x 869)
    (hpath5 : 1 ≤ x 872)
    (hpath6 : 1 ≤ x 873)
    : False := by
  by_cases hsplit : x 884 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R247J149t3_node482 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hsplit
  · have hr : 1 ≤ x 884 := by omega
    exact erdos1011_lp_n41_s10a5l7_R247J149t3_node491 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_node493 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 678)
    (hpath1 : x 646 ≤ 0)
    (hpath2 : 1 ≤ x 676)
    (hpath3 : 1 ≤ x 648)
    (hpath4 : 1 ≤ x 869)
    (hpath5 : 1 ≤ x 872)
    : False := by
  by_cases hsplit : x 873 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R247J149t3_node477 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 873 := by omega
    exact erdos1011_lp_n41_s10a5l7_R247J149t3_node492 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_node494 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 678)
    (hpath1 : x 646 ≤ 0)
    (hpath2 : 1 ≤ x 676)
    (hpath3 : 1 ≤ x 648)
    (hpath4 : 1 ≤ x 869)
    : False := by
  by_cases hsplit : x 872 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R247J149t3_node476 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 872 := by omega
    exact erdos1011_lp_n41_s10a5l7_R247J149t3_node493 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_node495 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 678)
    (hpath1 : x 646 ≤ 0)
    (hpath2 : 1 ≤ x 676)
    (hpath3 : 1 ≤ x 648)
    : False := by
  by_cases hsplit : x 869 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R247J149t3_node473 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 869 := by omega
    exact erdos1011_lp_n41_s10a5l7_R247J149t3_node494 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr


end ProofLab.Erdos1011N41
