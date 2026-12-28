import ProofLab.Erdos1011N41S10A5L5R255J229T3Tree1
import ProofLab.Erdos1011N41S10A5L5R255J229T3Tree4
import ProofLab.Erdos1011N41S10A5L5R255J229T3Tree8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J229t3_node72 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 549)
    (hpath1 : 1 ≤ x 557)
    (hpath2 : 1 ≤ x 550)
    (hpath3 : 1 ≤ x 552)
    (hpath4 : 1 ≤ x 553)
    (hpath5 : 1 ≤ x 581)
    (hpath6 : 1 ≤ x 556)
    (hpath7 : 1 ≤ x 558)
    (hpath8 : 1 ≤ x 613)
    (hpath9 : 1 ≤ x 564)
    (hpath10 : 1 ≤ x 568)
    (hpath11 : 1 ≤ x 580)
    (hpath12 : 1 ≤ x 584)
    (hpath13 : 1 ≤ x 588)
    : False := by
  by_cases hsplit : x 596 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R255J229t3_node38 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hsplit
  · have hr : 1 ≤ x 596 := by omega
    exact erdos1011_lp_n41_s10a5l5_R255J229t3_node71 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J229t3_node73 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 549)
    (hpath1 : 1 ≤ x 557)
    (hpath2 : 1 ≤ x 550)
    (hpath3 : 1 ≤ x 552)
    (hpath4 : 1 ≤ x 553)
    (hpath5 : 1 ≤ x 581)
    (hpath6 : 1 ≤ x 556)
    (hpath7 : 1 ≤ x 558)
    (hpath8 : 1 ≤ x 613)
    (hpath9 : 1 ≤ x 564)
    (hpath10 : 1 ≤ x 568)
    (hpath11 : 1 ≤ x 580)
    (hpath12 : 1 ≤ x 584)
    : False := by
  by_cases hsplit : x 588 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R255J229t3_node37 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hsplit
  · have hr : 1 ≤ x 588 := by omega
    exact erdos1011_lp_n41_s10a5l5_R255J229t3_node72 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J229t3_node74 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 549)
    (hpath1 : 1 ≤ x 557)
    (hpath2 : 1 ≤ x 550)
    (hpath3 : 1 ≤ x 552)
    (hpath4 : 1 ≤ x 553)
    (hpath5 : 1 ≤ x 581)
    (hpath6 : 1 ≤ x 556)
    (hpath7 : 1 ≤ x 558)
    (hpath8 : 1 ≤ x 613)
    (hpath9 : 1 ≤ x 564)
    (hpath10 : 1 ≤ x 568)
    (hpath11 : 1 ≤ x 580)
    : False := by
  by_cases hsplit : x 584 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R255J229t3_node36 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hsplit
  · have hr : 1 ≤ x 584 := by omega
    exact erdos1011_lp_n41_s10a5l5_R255J229t3_node73 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J229t3_node75 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 549)
    (hpath1 : 1 ≤ x 557)
    (hpath2 : 1 ≤ x 550)
    (hpath3 : 1 ≤ x 552)
    (hpath4 : 1 ≤ x 553)
    (hpath5 : 1 ≤ x 581)
    (hpath6 : 1 ≤ x 556)
    (hpath7 : 1 ≤ x 558)
    (hpath8 : 1 ≤ x 613)
    (hpath9 : 1 ≤ x 564)
    (hpath10 : 1 ≤ x 568)
    : False := by
  by_cases hsplit : x 580 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R255J229t3_node35 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hsplit
  · have hr : 1 ≤ x 580 := by omega
    exact erdos1011_lp_n41_s10a5l5_R255J229t3_node74 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J229t3_node76 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 549)
    (hpath1 : 1 ≤ x 557)
    (hpath2 : 1 ≤ x 550)
    (hpath3 : 1 ≤ x 552)
    (hpath4 : 1 ≤ x 553)
    (hpath5 : 1 ≤ x 581)
    (hpath6 : 1 ≤ x 556)
    (hpath7 : 1 ≤ x 558)
    (hpath8 : 1 ≤ x 613)
    (hpath9 : 1 ≤ x 564)
    : False := by
  by_cases hsplit : x 568 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R255J229t3_node34 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hsplit
  · have hr : 1 ≤ x 568 := by omega
    exact erdos1011_lp_n41_s10a5l5_R255J229t3_node75 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J229t3_node77 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 549)
    (hpath1 : 1 ≤ x 557)
    (hpath2 : 1 ≤ x 550)
    (hpath3 : 1 ≤ x 552)
    (hpath4 : 1 ≤ x 553)
    (hpath5 : 1 ≤ x 581)
    (hpath6 : 1 ≤ x 556)
    (hpath7 : 1 ≤ x 558)
    (hpath8 : 1 ≤ x 613)
    : False := by
  by_cases hsplit : x 564 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R255J229t3_node33 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hsplit
  · have hr : 1 ≤ x 564 := by omega
    exact erdos1011_lp_n41_s10a5l5_R255J229t3_node76 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J229t3_node78 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 549)
    (hpath1 : 1 ≤ x 557)
    (hpath2 : 1 ≤ x 550)
    (hpath3 : 1 ≤ x 552)
    (hpath4 : 1 ≤ x 553)
    (hpath5 : 1 ≤ x 581)
    (hpath6 : 1 ≤ x 556)
    (hpath7 : 1 ≤ x 558)
    : False := by
  by_cases hsplit : x 613 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R255J229t3_node32 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hsplit
  · have hr : 1 ≤ x 613 := by omega
    exact erdos1011_lp_n41_s10a5l5_R255J229t3_node77 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J229t3_node79 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 549)
    (hpath1 : 1 ≤ x 557)
    (hpath2 : 1 ≤ x 550)
    (hpath3 : 1 ≤ x 552)
    (hpath4 : 1 ≤ x 553)
    (hpath5 : 1 ≤ x 581)
    (hpath6 : 1 ≤ x 556)
    : False := by
  by_cases hsplit : x 558 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R255J229t3_node13 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hsplit
  · have hr : 1 ≤ x 558 := by omega
    exact erdos1011_lp_n41_s10a5l5_R255J229t3_node78 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hr


end ProofLab.Erdos1011N41
