import ProofLab.Erdos1011N41S10A5L5R255J229T3Tree0
import ProofLab.Erdos1011N41S10A5L5R255J229T3Tree1
import ProofLab.Erdos1011N41S10A5L5R255J229T3Tree9

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J229t3_node80 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 549)
    (hpath1 : 1 ≤ x 557)
    (hpath2 : 1 ≤ x 550)
    (hpath3 : 1 ≤ x 552)
    (hpath4 : 1 ≤ x 553)
    (hpath5 : 1 ≤ x 581)
    : False := by
  by_cases hsplit : x 556 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R255J229t3_node12 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 556 := by omega
    exact erdos1011_lp_n41_s10a5l5_R255J229t3_node79 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J229t3_node81 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 549)
    (hpath1 : 1 ≤ x 557)
    (hpath2 : 1 ≤ x 550)
    (hpath3 : 1 ≤ x 552)
    (hpath4 : 1 ≤ x 553)
    : False := by
  by_cases hsplit : x 581 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R255J229t3_node11 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 581 := by omega
    exact erdos1011_lp_n41_s10a5l5_R255J229t3_node80 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J229t3_node82 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 549)
    (hpath1 : 1 ≤ x 557)
    (hpath2 : 1 ≤ x 550)
    (hpath3 : 1 ≤ x 552)
    : False := by
  by_cases hsplit : x 553 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R255J229t3_node10 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 553 := by omega
    exact erdos1011_lp_n41_s10a5l5_R255J229t3_node81 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J229t3_node83 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 549)
    (hpath1 : 1 ≤ x 557)
    (hpath2 : 1 ≤ x 550)
    : False := by
  by_cases hsplit : x 552 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R255J229t3_node9 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 552 := by omega
    exact erdos1011_lp_n41_s10a5l5_R255J229t3_node82 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J229t3_node84 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 549)
    (hpath1 : 1 ≤ x 557)
    : False := by
  by_cases hsplit : x 550 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R255J229t3_node8 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 550 := by omega
    exact erdos1011_lp_n41_s10a5l5_R255J229t3_node83 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J229t3_node85 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 549)
    : False := by
  by_cases hsplit : x 557 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R255J229t3_node7 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 557 := by omega
    exact erdos1011_lp_n41_s10a5l5_R255J229t3_node84 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J229t3_node86 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 549 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R255J229t3_node6 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 549 := by omega
    exact erdos1011_lp_n41_s10a5l5_R255J229t3_node85 x hrows hbounds hidx hr


end ProofLab.Erdos1011N41
