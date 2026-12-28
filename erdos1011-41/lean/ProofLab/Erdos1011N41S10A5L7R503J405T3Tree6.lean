import ProofLab.Erdos1011N41S10A5L7R503J405T3Tree2
import ProofLab.Erdos1011N41S10A5L7R503J405T3Tree3
import ProofLab.Erdos1011N41S10A5L7R503J405T3Tree5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R503J405t3_node48 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 686 ≤ 0)
    (hpath1 : x 646 ≤ 0)
    (hpath2 : 1 ≤ x 740)
    (hpath3 : 1 ≤ x 616)
    (hpath4 : 1 ≤ x 524)
    (hpath5 : 1 ≤ x 518)
    (hpath6 : 1 ≤ x 550)
    (hpath7 : 1 ≤ x 556)
    (hpath8 : 1 ≤ x 558)
    (hpath9 : 1 ≤ x 525)
    : False := by
  by_cases hsplit : x 942 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R503J405t3_node28 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hsplit
  · have hr : 1 ≤ x 942 := by omega
    exact erdos1011_lp_n41_s10a5l7_R503J405t3_node47 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R503J405t3_node49 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 686 ≤ 0)
    (hpath1 : x 646 ≤ 0)
    (hpath2 : 1 ≤ x 740)
    (hpath3 : 1 ≤ x 616)
    (hpath4 : 1 ≤ x 524)
    (hpath5 : 1 ≤ x 518)
    (hpath6 : 1 ≤ x 550)
    (hpath7 : 1 ≤ x 556)
    (hpath8 : 1 ≤ x 558)
    : False := by
  by_cases hsplit : x 525 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R503J405t3_node27 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hsplit
  · have hr : 1 ≤ x 525 := by omega
    exact erdos1011_lp_n41_s10a5l7_R503J405t3_node48 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R503J405t3_node50 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 686 ≤ 0)
    (hpath1 : x 646 ≤ 0)
    (hpath2 : 1 ≤ x 740)
    (hpath3 : 1 ≤ x 616)
    (hpath4 : 1 ≤ x 524)
    (hpath5 : 1 ≤ x 518)
    (hpath6 : 1 ≤ x 550)
    (hpath7 : 1 ≤ x 556)
    : False := by
  by_cases hsplit : x 558 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R503J405t3_node26 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hsplit
  · have hr : 1 ≤ x 558 := by omega
    exact erdos1011_lp_n41_s10a5l7_R503J405t3_node49 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R503J405t3_node51 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 686 ≤ 0)
    (hpath1 : x 646 ≤ 0)
    (hpath2 : 1 ≤ x 740)
    (hpath3 : 1 ≤ x 616)
    (hpath4 : 1 ≤ x 524)
    (hpath5 : 1 ≤ x 518)
    (hpath6 : 1 ≤ x 550)
    : False := by
  by_cases hsplit : x 556 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R503J405t3_node25 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hsplit
  · have hr : 1 ≤ x 556 := by omega
    exact erdos1011_lp_n41_s10a5l7_R503J405t3_node50 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R503J405t3_node52 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 686 ≤ 0)
    (hpath1 : x 646 ≤ 0)
    (hpath2 : 1 ≤ x 740)
    (hpath3 : 1 ≤ x 616)
    (hpath4 : 1 ≤ x 524)
    (hpath5 : 1 ≤ x 518)
    : False := by
  by_cases hsplit : x 550 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R503J405t3_node24 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 550 := by omega
    exact erdos1011_lp_n41_s10a5l7_R503J405t3_node51 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R503J405t3_node53 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 686 ≤ 0)
    (hpath1 : x 646 ≤ 0)
    (hpath2 : 1 ≤ x 740)
    (hpath3 : 1 ≤ x 616)
    (hpath4 : 1 ≤ x 524)
    : False := by
  by_cases hsplit : x 518 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R503J405t3_node23 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 518 := by omega
    exact erdos1011_lp_n41_s10a5l7_R503J405t3_node52 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R503J405t3_node54 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 686 ≤ 0)
    (hpath1 : x 646 ≤ 0)
    (hpath2 : 1 ≤ x 740)
    (hpath3 : 1 ≤ x 616)
    : False := by
  by_cases hsplit : x 524 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R503J405t3_node22 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 524 := by omega
    exact erdos1011_lp_n41_s10a5l7_R503J405t3_node53 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R503J405t3_node55 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 686 ≤ 0)
    (hpath1 : x 646 ≤ 0)
    (hpath2 : 1 ≤ x 740)
    : False := by
  by_cases hsplit : x 616 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R503J405t3_node21 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 616 := by omega
    exact erdos1011_lp_n41_s10a5l7_R503J405t3_node54 x hrows hbounds hidx hpath0 hpath1 hpath2 hr


end ProofLab.Erdos1011N41
