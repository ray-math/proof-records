import ProofLab.Erdos1011N41S10A5L7R1013J405T3Tree0
import ProofLab.Erdos1011N41S10A5L7R1013J405T3Tree1
import ProofLab.Erdos1011N41S10A5L7R1013J405T3Tree3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R1013J405t3_node32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 436 ≤ 0)
    (hpath1 : x 548 ≤ 0)
    (hpath2 : 1 ≤ x 616)
    (hpath3 : 1 ≤ x 613)
    (hpath4 : 1 ≤ x 516)
    (hpath5 : 1 ≤ x 520)
    (hpath6 : 1 ≤ x 628)
    (hpath7 : 1 ≤ x 740)
    (hpath8 : 1 ≤ x 868)
    (hpath9 : 1 ≤ x 430)
    : False := by
  by_cases hsplit : x 486 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R1013J405t3_node8 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hsplit
  · have hr : 1 ≤ x 486 := by omega
    exact erdos1011_lp_n41_s10a5l7_R1013J405t3_node31 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R1013J405t3_node33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 436 ≤ 0)
    (hpath1 : x 548 ≤ 0)
    (hpath2 : 1 ≤ x 616)
    (hpath3 : 1 ≤ x 613)
    (hpath4 : 1 ≤ x 516)
    (hpath5 : 1 ≤ x 520)
    (hpath6 : 1 ≤ x 628)
    (hpath7 : 1 ≤ x 740)
    (hpath8 : 1 ≤ x 868)
    : False := by
  by_cases hsplit : x 430 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R1013J405t3_node7 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hsplit
  · have hr : 1 ≤ x 430 := by omega
    exact erdos1011_lp_n41_s10a5l7_R1013J405t3_node32 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R1013J405t3_node34 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 436 ≤ 0)
    (hpath1 : x 548 ≤ 0)
    (hpath2 : 1 ≤ x 616)
    (hpath3 : 1 ≤ x 613)
    (hpath4 : 1 ≤ x 516)
    (hpath5 : 1 ≤ x 520)
    (hpath6 : 1 ≤ x 628)
    (hpath7 : 1 ≤ x 740)
    : False := by
  by_cases hsplit : x 868 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R1013J405t3_node6 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hsplit
  · have hr : 1 ≤ x 868 := by omega
    exact erdos1011_lp_n41_s10a5l7_R1013J405t3_node33 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R1013J405t3_node35 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 436 ≤ 0)
    (hpath1 : x 548 ≤ 0)
    (hpath2 : 1 ≤ x 616)
    (hpath3 : 1 ≤ x 613)
    (hpath4 : 1 ≤ x 516)
    (hpath5 : 1 ≤ x 520)
    (hpath6 : 1 ≤ x 628)
    : False := by
  by_cases hsplit : x 740 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R1013J405t3_node5 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hsplit
  · have hr : 1 ≤ x 740 := by omega
    exact erdos1011_lp_n41_s10a5l7_R1013J405t3_node34 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R1013J405t3_node36 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 436 ≤ 0)
    (hpath1 : x 548 ≤ 0)
    (hpath2 : 1 ≤ x 616)
    (hpath3 : 1 ≤ x 613)
    (hpath4 : 1 ≤ x 516)
    (hpath5 : 1 ≤ x 520)
    : False := by
  by_cases hsplit : x 628 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R1013J405t3_node4 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 628 := by omega
    exact erdos1011_lp_n41_s10a5l7_R1013J405t3_node35 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R1013J405t3_node37 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 436 ≤ 0)
    (hpath1 : x 548 ≤ 0)
    (hpath2 : 1 ≤ x 616)
    (hpath3 : 1 ≤ x 613)
    (hpath4 : 1 ≤ x 516)
    : False := by
  by_cases hsplit : x 520 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R1013J405t3_node3 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 520 := by omega
    exact erdos1011_lp_n41_s10a5l7_R1013J405t3_node36 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R1013J405t3_node38 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 436 ≤ 0)
    (hpath1 : x 548 ≤ 0)
    (hpath2 : 1 ≤ x 616)
    (hpath3 : 1 ≤ x 613)
    : False := by
  by_cases hsplit : x 516 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R1013J405t3_node2 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 516 := by omega
    exact erdos1011_lp_n41_s10a5l7_R1013J405t3_node37 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R1013J405t3_node39 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 436 ≤ 0)
    (hpath1 : x 548 ≤ 0)
    (hpath2 : 1 ≤ x 616)
    : False := by
  by_cases hsplit : x 613 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R1013J405t3_node1 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 613 := by omega
    exact erdos1011_lp_n41_s10a5l7_R1013J405t3_node38 x hrows hbounds hidx hpath0 hpath1 hpath2 hr


end ProofLab.Erdos1011N41
