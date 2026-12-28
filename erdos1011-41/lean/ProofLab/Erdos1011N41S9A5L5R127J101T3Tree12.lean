import ProofLab.Erdos1011N41S9A5L5R127J101T3Tree11
import ProofLab.Erdos1011N41S9A5L5R127J101T3Tree3
import ProofLab.Erdos1011N41S9A5L5R127J101T3Tree4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t3_node96 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 325)
    (hpath1 : 1 ≤ x 326)
    (hpath2 : 1 ≤ x 329)
    (hpath3 : 1 ≤ x 334)
    (hpath4 : 1 ≤ x 340)
    (hpath5 : 1 ≤ x 342)
    (hpath6 : 1 ≤ x 357)
    (hpath7 : 1 ≤ x 328)
    : False := by
  by_cases hsplit : x 360 ≤ 0
  · exact erdos1011_lp_n41_s9a5l5_R127J101t3_node94 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hsplit
  · have hr : 1 ≤ x 360 := by omega
    exact erdos1011_lp_n41_s9a5l5_R127J101t3_node95 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t3_node97 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 325)
    (hpath1 : 1 ≤ x 326)
    (hpath2 : 1 ≤ x 329)
    (hpath3 : 1 ≤ x 334)
    (hpath4 : 1 ≤ x 340)
    (hpath5 : 1 ≤ x 342)
    (hpath6 : 1 ≤ x 357)
    : False := by
  by_cases hsplit : x 328 ≤ 0
  · exact erdos1011_lp_n41_s9a5l5_R127J101t3_node91 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hsplit
  · have hr : 1 ≤ x 328 := by omega
    exact erdos1011_lp_n41_s9a5l5_R127J101t3_node96 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t3_node98 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 325)
    (hpath1 : 1 ≤ x 326)
    (hpath2 : 1 ≤ x 329)
    (hpath3 : 1 ≤ x 334)
    (hpath4 : 1 ≤ x 340)
    (hpath5 : 1 ≤ x 342)
    : False := by
  by_cases hsplit : x 357 ≤ 0
  · exact erdos1011_lp_n41_s9a5l5_R127J101t3_node90 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 357 := by omega
    exact erdos1011_lp_n41_s9a5l5_R127J101t3_node97 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t3_node99 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 325)
    (hpath1 : 1 ≤ x 326)
    (hpath2 : 1 ≤ x 329)
    (hpath3 : 1 ≤ x 334)
    (hpath4 : 1 ≤ x 340)
    : False := by
  by_cases hsplit : x 342 ≤ 0
  · exact erdos1011_lp_n41_s9a5l5_R127J101t3_node35 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 342 := by omega
    exact erdos1011_lp_n41_s9a5l5_R127J101t3_node98 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t3_node100 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 325)
    (hpath1 : 1 ≤ x 326)
    (hpath2 : 1 ≤ x 329)
    (hpath3 : 1 ≤ x 334)
    : False := by
  by_cases hsplit : x 340 ≤ 0
  · exact erdos1011_lp_n41_s9a5l5_R127J101t3_node34 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 340 := by omega
    exact erdos1011_lp_n41_s9a5l5_R127J101t3_node99 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t3_node101 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 325)
    (hpath1 : 1 ≤ x 326)
    (hpath2 : 1 ≤ x 329)
    : False := by
  by_cases hsplit : x 334 ≤ 0
  · exact erdos1011_lp_n41_s9a5l5_R127J101t3_node31 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 334 := by omega
    exact erdos1011_lp_n41_s9a5l5_R127J101t3_node100 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t3_node102 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 325)
    (hpath1 : 1 ≤ x 326)
    : False := by
  by_cases hsplit : x 329 ≤ 0
  · exact erdos1011_lp_n41_s9a5l5_R127J101t3_node30 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 329 := by omega
    exact erdos1011_lp_n41_s9a5l5_R127J101t3_node101 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t3_node103 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 325)
    : False := by
  by_cases hsplit : x 326 ≤ 0
  · exact erdos1011_lp_n41_s9a5l5_R127J101t3_node29 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 326 := by omega
    exact erdos1011_lp_n41_s9a5l5_R127J101t3_node102 x hrows hbounds hidx hpath0 hr


end ProofLab.Erdos1011N41
