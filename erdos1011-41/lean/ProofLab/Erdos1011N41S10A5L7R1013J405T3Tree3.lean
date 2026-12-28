import ProofLab.Erdos1011N41S10A5L7R1013J405T3Tree1
import ProofLab.Erdos1011N41S10A5L7R1013J405T3Tree2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R1013J405t3_node24 (x : Nat → Int)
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
    (hpath10 : 1 ≤ x 486)
    (hpath11 : 1 ≤ x 492)
    (hpath12 : 1 ≤ x 493)
    (hpath13 : 1 ≤ x 494)
    (hpath14 : 1 ≤ x 517)
    (hpath15 : 1 ≤ x 518)
    (hpath16 : 1 ≤ x 521)
    (hpath17 : 1 ≤ x 524)
    : False := by
  by_cases hsplit : x 438 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R1013J405t3_node16 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hsplit
  · have hr : 1 ≤ x 438 := by omega
    exact erdos1011_lp_n41_s10a5l7_R1013J405t3_node23 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R1013J405t3_node25 (x : Nat → Int)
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
    (hpath10 : 1 ≤ x 486)
    (hpath11 : 1 ≤ x 492)
    (hpath12 : 1 ≤ x 493)
    (hpath13 : 1 ≤ x 494)
    (hpath14 : 1 ≤ x 517)
    (hpath15 : 1 ≤ x 518)
    (hpath16 : 1 ≤ x 521)
    : False := by
  by_cases hsplit : x 524 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R1013J405t3_node15 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hsplit
  · have hr : 1 ≤ x 524 := by omega
    exact erdos1011_lp_n41_s10a5l7_R1013J405t3_node24 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R1013J405t3_node26 (x : Nat → Int)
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
    (hpath10 : 1 ≤ x 486)
    (hpath11 : 1 ≤ x 492)
    (hpath12 : 1 ≤ x 493)
    (hpath13 : 1 ≤ x 494)
    (hpath14 : 1 ≤ x 517)
    (hpath15 : 1 ≤ x 518)
    : False := by
  by_cases hsplit : x 521 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R1013J405t3_node14 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hsplit
  · have hr : 1 ≤ x 521 := by omega
    exact erdos1011_lp_n41_s10a5l7_R1013J405t3_node25 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R1013J405t3_node27 (x : Nat → Int)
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
    (hpath10 : 1 ≤ x 486)
    (hpath11 : 1 ≤ x 492)
    (hpath12 : 1 ≤ x 493)
    (hpath13 : 1 ≤ x 494)
    (hpath14 : 1 ≤ x 517)
    : False := by
  by_cases hsplit : x 518 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R1013J405t3_node13 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hsplit
  · have hr : 1 ≤ x 518 := by omega
    exact erdos1011_lp_n41_s10a5l7_R1013J405t3_node26 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R1013J405t3_node28 (x : Nat → Int)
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
    (hpath10 : 1 ≤ x 486)
    (hpath11 : 1 ≤ x 492)
    (hpath12 : 1 ≤ x 493)
    (hpath13 : 1 ≤ x 494)
    : False := by
  by_cases hsplit : x 517 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R1013J405t3_node12 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hsplit
  · have hr : 1 ≤ x 517 := by omega
    exact erdos1011_lp_n41_s10a5l7_R1013J405t3_node27 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R1013J405t3_node29 (x : Nat → Int)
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
    (hpath10 : 1 ≤ x 486)
    (hpath11 : 1 ≤ x 492)
    (hpath12 : 1 ≤ x 493)
    : False := by
  by_cases hsplit : x 494 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R1013J405t3_node11 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hsplit
  · have hr : 1 ≤ x 494 := by omega
    exact erdos1011_lp_n41_s10a5l7_R1013J405t3_node28 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R1013J405t3_node30 (x : Nat → Int)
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
    (hpath10 : 1 ≤ x 486)
    (hpath11 : 1 ≤ x 492)
    : False := by
  by_cases hsplit : x 493 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R1013J405t3_node10 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hsplit
  · have hr : 1 ≤ x 493 := by omega
    exact erdos1011_lp_n41_s10a5l7_R1013J405t3_node29 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R1013J405t3_node31 (x : Nat → Int)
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
    (hpath10 : 1 ≤ x 486)
    : False := by
  by_cases hsplit : x 492 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R1013J405t3_node9 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hsplit
  · have hr : 1 ≤ x 492 := by omega
    exact erdos1011_lp_n41_s10a5l7_R1013J405t3_node30 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hr


end ProofLab.Erdos1011N41
