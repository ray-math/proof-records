import ProofLab.Erdos1011N41S10A5L7R511J405T2Tree0
import ProofLab.Erdos1011N41S10A5L7R511J405T2Tree3
import ProofLab.Erdos1011N41S10A5L7R511J405T2Tree4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R511J405t2_node40 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 678 ≤ 0)
    (hpath1 : x 684 ≤ 0)
    (hpath2 : x 646 ≤ 0)
    (hpath3 : 1 ≤ x 518)
    (hpath4 : 1 ≤ x 550)
    (hpath5 : 1 ≤ x 524)
    (hpath6 : 1 ≤ x 556)
    (hpath7 : 1 ≤ x 526)
    (hpath8 : 1 ≤ x 558)
    (hpath9 : 1 ≤ x 740)
    (hpath10 : 1 ≤ x 616)
    : False := by
  by_cases hsplit : x 868 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R511J405t2_node26 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hsplit
  · have hr : 1 ≤ x 868 := by omega
    exact erdos1011_lp_n41_s10a5l7_R511J405t2_node39 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R511J405t2_node41 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 678 ≤ 0)
    (hpath1 : x 684 ≤ 0)
    (hpath2 : x 646 ≤ 0)
    (hpath3 : 1 ≤ x 518)
    (hpath4 : 1 ≤ x 550)
    (hpath5 : 1 ≤ x 524)
    (hpath6 : 1 ≤ x 556)
    (hpath7 : 1 ≤ x 526)
    (hpath8 : 1 ≤ x 558)
    (hpath9 : 1 ≤ x 740)
    : False := by
  by_cases hsplit : x 616 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R511J405t2_node25 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hsplit
  · have hr : 1 ≤ x 616 := by omega
    exact erdos1011_lp_n41_s10a5l7_R511J405t2_node40 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R511J405t2_node42 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 678 ≤ 0)
    (hpath1 : x 684 ≤ 0)
    (hpath2 : x 646 ≤ 0)
    (hpath3 : 1 ≤ x 518)
    (hpath4 : 1 ≤ x 550)
    (hpath5 : 1 ≤ x 524)
    (hpath6 : 1 ≤ x 556)
    (hpath7 : 1 ≤ x 526)
    (hpath8 : 1 ≤ x 558)
    : False := by
  by_cases hsplit : x 740 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R511J405t2_node24 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hsplit
  · have hr : 1 ≤ x 740 := by omega
    exact erdos1011_lp_n41_s10a5l7_R511J405t2_node41 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R511J405t2_node43 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 678 ≤ 0)
    (hpath1 : x 684 ≤ 0)
    (hpath2 : x 646 ≤ 0)
    (hpath3 : 1 ≤ x 518)
    (hpath4 : 1 ≤ x 550)
    (hpath5 : 1 ≤ x 524)
    (hpath6 : 1 ≤ x 556)
    (hpath7 : 1 ≤ x 526)
    : False := by
  by_cases hsplit : x 558 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R511J405t2_node5 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hsplit
  · have hr : 1 ≤ x 558 := by omega
    exact erdos1011_lp_n41_s10a5l7_R511J405t2_node42 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R511J405t2_node44 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 678 ≤ 0)
    (hpath1 : x 684 ≤ 0)
    (hpath2 : x 646 ≤ 0)
    (hpath3 : 1 ≤ x 518)
    (hpath4 : 1 ≤ x 550)
    (hpath5 : 1 ≤ x 524)
    (hpath6 : 1 ≤ x 556)
    : False := by
  by_cases hsplit : x 526 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R511J405t2_node4 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hsplit
  · have hr : 1 ≤ x 526 := by omega
    exact erdos1011_lp_n41_s10a5l7_R511J405t2_node43 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R511J405t2_node45 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 678 ≤ 0)
    (hpath1 : x 684 ≤ 0)
    (hpath2 : x 646 ≤ 0)
    (hpath3 : 1 ≤ x 518)
    (hpath4 : 1 ≤ x 550)
    (hpath5 : 1 ≤ x 524)
    : False := by
  by_cases hsplit : x 556 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R511J405t2_node3 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 556 := by omega
    exact erdos1011_lp_n41_s10a5l7_R511J405t2_node44 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R511J405t2_node46 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 678 ≤ 0)
    (hpath1 : x 684 ≤ 0)
    (hpath2 : x 646 ≤ 0)
    (hpath3 : 1 ≤ x 518)
    (hpath4 : 1 ≤ x 550)
    : False := by
  by_cases hsplit : x 524 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R511J405t2_node2 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 524 := by omega
    exact erdos1011_lp_n41_s10a5l7_R511J405t2_node45 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R511J405t2_node47 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 678 ≤ 0)
    (hpath1 : x 684 ≤ 0)
    (hpath2 : x 646 ≤ 0)
    (hpath3 : 1 ≤ x 518)
    : False := by
  by_cases hsplit : x 550 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R511J405t2_node1 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 550 := by omega
    exact erdos1011_lp_n41_s10a5l7_R511J405t2_node46 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr


end ProofLab.Erdos1011N41
