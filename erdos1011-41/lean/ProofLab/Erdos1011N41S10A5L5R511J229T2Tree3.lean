import ProofLab.Erdos1011N41S10A5L5R511J229T2Tree1
import ProofLab.Erdos1011N41S10A5L5R511J229T2Tree2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R511J229t2_node24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 511 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 511 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 613)
    (hpath1 : 1 ≤ x 461)
    (hpath2 : 1 ≤ x 462)
    (hpath3 : 1 ≤ x 468)
    (hpath4 : 1 ≤ x 470)
    (hpath5 : 1 ≤ x 472)
    (hpath6 : 1 ≤ x 484)
    (hpath7 : 1 ≤ x 616)
    (hpath8 : 1 ≤ x 644)
    (hpath9 : 1 ≤ x 676)
    (hpath10 : 1 ≤ x 3)
    (hpath11 : 1 ≤ x 15)
    (hpath12 : 1 ≤ x 740)
    (hpath13 : 1 ≤ x 8)
    (hpath14 : 1 ≤ x 16)
    (hpath15 : 1 ≤ x 36)
    : False := by
  by_cases hsplit : x 17 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R511J229t2_node22 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hsplit
  · have hr : 1 ≤ x 17 := by omega
    exact erdos1011_lp_n41_s10a5l5_R511J229t2_node23 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R511J229t2_node25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 511 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 511 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 613)
    (hpath1 : 1 ≤ x 461)
    (hpath2 : 1 ≤ x 462)
    (hpath3 : 1 ≤ x 468)
    (hpath4 : 1 ≤ x 470)
    (hpath5 : 1 ≤ x 472)
    (hpath6 : 1 ≤ x 484)
    (hpath7 : 1 ≤ x 616)
    (hpath8 : 1 ≤ x 644)
    (hpath9 : 1 ≤ x 676)
    (hpath10 : 1 ≤ x 3)
    (hpath11 : 1 ≤ x 15)
    (hpath12 : 1 ≤ x 740)
    (hpath13 : 1 ≤ x 8)
    (hpath14 : 1 ≤ x 16)
    : False := by
  by_cases hsplit : x 36 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R511J229t2_node21 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hsplit
  · have hr : 1 ≤ x 36 := by omega
    exact erdos1011_lp_n41_s10a5l5_R511J229t2_node24 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R511J229t2_node26 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 511 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 511 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 613)
    (hpath1 : 1 ≤ x 461)
    (hpath2 : 1 ≤ x 462)
    (hpath3 : 1 ≤ x 468)
    (hpath4 : 1 ≤ x 470)
    (hpath5 : 1 ≤ x 472)
    (hpath6 : 1 ≤ x 484)
    (hpath7 : 1 ≤ x 616)
    (hpath8 : 1 ≤ x 644)
    (hpath9 : 1 ≤ x 676)
    (hpath10 : 1 ≤ x 3)
    (hpath11 : 1 ≤ x 15)
    (hpath12 : 1 ≤ x 740)
    (hpath13 : 1 ≤ x 8)
    : False := by
  by_cases hsplit : x 16 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R511J229t2_node18 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hsplit
  · have hr : 1 ≤ x 16 := by omega
    exact erdos1011_lp_n41_s10a5l5_R511J229t2_node25 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R511J229t2_node27 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 511 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 511 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 613)
    (hpath1 : 1 ≤ x 461)
    (hpath2 : 1 ≤ x 462)
    (hpath3 : 1 ≤ x 468)
    (hpath4 : 1 ≤ x 470)
    (hpath5 : 1 ≤ x 472)
    (hpath6 : 1 ≤ x 484)
    (hpath7 : 1 ≤ x 616)
    (hpath8 : 1 ≤ x 644)
    (hpath9 : 1 ≤ x 676)
    (hpath10 : 1 ≤ x 3)
    (hpath11 : 1 ≤ x 15)
    (hpath12 : 1 ≤ x 740)
    : False := by
  by_cases hsplit : x 8 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R511J229t2_node17 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hsplit
  · have hr : 1 ≤ x 8 := by omega
    exact erdos1011_lp_n41_s10a5l5_R511J229t2_node26 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R511J229t2_node28 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 511 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 511 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 613)
    (hpath1 : 1 ≤ x 461)
    (hpath2 : 1 ≤ x 462)
    (hpath3 : 1 ≤ x 468)
    (hpath4 : 1 ≤ x 470)
    (hpath5 : 1 ≤ x 472)
    (hpath6 : 1 ≤ x 484)
    (hpath7 : 1 ≤ x 616)
    (hpath8 : 1 ≤ x 644)
    (hpath9 : 1 ≤ x 676)
    (hpath10 : 1 ≤ x 3)
    (hpath11 : 1 ≤ x 15)
    : False := by
  by_cases hsplit : x 740 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R511J229t2_node16 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hsplit
  · have hr : 1 ≤ x 740 := by omega
    exact erdos1011_lp_n41_s10a5l5_R511J229t2_node27 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R511J229t2_node29 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 511 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 511 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 613)
    (hpath1 : 1 ≤ x 461)
    (hpath2 : 1 ≤ x 462)
    (hpath3 : 1 ≤ x 468)
    (hpath4 : 1 ≤ x 470)
    (hpath5 : 1 ≤ x 472)
    (hpath6 : 1 ≤ x 484)
    (hpath7 : 1 ≤ x 616)
    (hpath8 : 1 ≤ x 644)
    (hpath9 : 1 ≤ x 676)
    (hpath10 : 1 ≤ x 3)
    : False := by
  by_cases hsplit : x 15 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R511J229t2_node15 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hsplit
  · have hr : 1 ≤ x 15 := by omega
    exact erdos1011_lp_n41_s10a5l5_R511J229t2_node28 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R511J229t2_node30 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 511 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 511 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 613)
    (hpath1 : 1 ≤ x 461)
    (hpath2 : 1 ≤ x 462)
    (hpath3 : 1 ≤ x 468)
    (hpath4 : 1 ≤ x 470)
    (hpath5 : 1 ≤ x 472)
    (hpath6 : 1 ≤ x 484)
    (hpath7 : 1 ≤ x 616)
    (hpath8 : 1 ≤ x 644)
    (hpath9 : 1 ≤ x 676)
    : False := by
  by_cases hsplit : x 3 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R511J229t2_node14 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hsplit
  · have hr : 1 ≤ x 3 := by omega
    exact erdos1011_lp_n41_s10a5l5_R511J229t2_node29 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R511J229t2_node31 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 511 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 511 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 613)
    (hpath1 : 1 ≤ x 461)
    (hpath2 : 1 ≤ x 462)
    (hpath3 : 1 ≤ x 468)
    (hpath4 : 1 ≤ x 470)
    (hpath5 : 1 ≤ x 472)
    (hpath6 : 1 ≤ x 484)
    (hpath7 : 1 ≤ x 616)
    (hpath8 : 1 ≤ x 644)
    : False := by
  by_cases hsplit : x 676 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R511J229t2_node13 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hsplit
  · have hr : 1 ≤ x 676 := by omega
    exact erdos1011_lp_n41_s10a5l5_R511J229t2_node30 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hr


end ProofLab.Erdos1011N41
