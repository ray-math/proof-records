import ProofLab.Erdos1011SparseS10A5L5KeyR255J229T3R255J229T3Tree0
import ProofLab.Erdos1011SparseS10A5L5KeyR255J229T3R255J229T3Tree1
import ProofLab.Erdos1011SparseS10A5L5KeyR255J229T3R255J229T3Tree2

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J229t3_node24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 549)
    (hpath1 : 1 ≤ x 550)
    (hpath2 : 1 ≤ x 552)
    (hpath3 : 1 ≤ x 553)
    (hpath4 : 1 ≤ x 556)
    (hpath5 : 1 ≤ x 557)
    (hpath6 : 1 ≤ x 558)
    (hpath7 : 1 ≤ x 564)
    : False := by
  by_cases hsplit : x 566 ≤ 0
  · exact erdos1011_lp_s10a5l5_R255J229t3_node8 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hsplit
  · have hr : 1 ≤ x 566 := by omega
    exact erdos1011_lp_s10a5l5_R255J229t3_node23 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J229t3_node25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 549)
    (hpath1 : 1 ≤ x 550)
    (hpath2 : 1 ≤ x 552)
    (hpath3 : 1 ≤ x 553)
    (hpath4 : 1 ≤ x 556)
    (hpath5 : 1 ≤ x 557)
    (hpath6 : 1 ≤ x 558)
    : False := by
  by_cases hsplit : x 564 ≤ 0
  · exact erdos1011_lp_s10a5l5_R255J229t3_node7 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hsplit
  · have hr : 1 ≤ x 564 := by omega
    exact erdos1011_lp_s10a5l5_R255J229t3_node24 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J229t3_node26 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 549)
    (hpath1 : 1 ≤ x 550)
    (hpath2 : 1 ≤ x 552)
    (hpath3 : 1 ≤ x 553)
    (hpath4 : 1 ≤ x 556)
    (hpath5 : 1 ≤ x 557)
    : False := by
  by_cases hsplit : x 558 ≤ 0
  · exact erdos1011_lp_s10a5l5_R255J229t3_node6 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 558 := by omega
    exact erdos1011_lp_s10a5l5_R255J229t3_node25 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J229t3_node27 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 549)
    (hpath1 : 1 ≤ x 550)
    (hpath2 : 1 ≤ x 552)
    (hpath3 : 1 ≤ x 553)
    (hpath4 : 1 ≤ x 556)
    : False := by
  by_cases hsplit : x 557 ≤ 0
  · exact erdos1011_lp_s10a5l5_R255J229t3_node5 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 557 := by omega
    exact erdos1011_lp_s10a5l5_R255J229t3_node26 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J229t3_node28 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 549)
    (hpath1 : 1 ≤ x 550)
    (hpath2 : 1 ≤ x 552)
    (hpath3 : 1 ≤ x 553)
    : False := by
  by_cases hsplit : x 556 ≤ 0
  · exact erdos1011_lp_s10a5l5_R255J229t3_node4 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 556 := by omega
    exact erdos1011_lp_s10a5l5_R255J229t3_node27 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J229t3_node29 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 549)
    (hpath1 : 1 ≤ x 550)
    (hpath2 : 1 ≤ x 552)
    : False := by
  by_cases hsplit : x 553 ≤ 0
  · exact erdos1011_lp_s10a5l5_R255J229t3_node3 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 553 := by omega
    exact erdos1011_lp_s10a5l5_R255J229t3_node28 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J229t3_node30 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 549)
    (hpath1 : 1 ≤ x 550)
    : False := by
  by_cases hsplit : x 552 ≤ 0
  · exact erdos1011_lp_s10a5l5_R255J229t3_node2 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 552 := by omega
    exact erdos1011_lp_s10a5l5_R255J229t3_node29 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J229t3_node31 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 549)
    : False := by
  by_cases hsplit : x 550 ≤ 0
  · exact erdos1011_lp_s10a5l5_R255J229t3_node1 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 550 := by omega
    exact erdos1011_lp_s10a5l5_R255J229t3_node30 x hrows hbounds hidx hpath0 hr

