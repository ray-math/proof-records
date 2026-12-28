import ProofLab.Erdos1011N41S10A5L5R253J101T3Tree15
import ProofLab.Erdos1011N41S10A5L5R253J101T3Tree19
import ProofLab.Erdos1011N41S10A5L5R253J101T3Tree24
import ProofLab.Erdos1011N41S10A5L5R253J101T3Tree29
import ProofLab.Erdos1011N41S10A5L5R253J101T3Tree31

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_node256 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 613)
    (hpath1 : 1 ≤ x 566)
    (hpath2 : 1 ≤ x 568)
    (hpath3 : 1 ≤ x 580)
    (hpath4 : 1 ≤ x 582)
    (hpath5 : 1 ≤ x 584)
    (hpath6 : 1 ≤ x 588)
    (hpath7 : 1 ≤ x 596)
    (hpath8 : 1 ≤ x 581)
    (hpath9 : 1 ≤ x 616)
    (hpath10 : 1 ≤ x 644)
    (hpath11 : 1 ≤ x 676)
    : False := by
  by_cases hsplit : x 748 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R253J101t3_node252 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hsplit
  · have hr : 1 ≤ x 748 := by omega
    exact erdos1011_lp_n41_s10a5l5_R253J101t3_node255 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_node257 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 613)
    (hpath1 : 1 ≤ x 566)
    (hpath2 : 1 ≤ x 568)
    (hpath3 : 1 ≤ x 580)
    (hpath4 : 1 ≤ x 582)
    (hpath5 : 1 ≤ x 584)
    (hpath6 : 1 ≤ x 588)
    (hpath7 : 1 ≤ x 596)
    (hpath8 : 1 ≤ x 581)
    (hpath9 : 1 ≤ x 616)
    (hpath10 : 1 ≤ x 644)
    : False := by
  by_cases hsplit : x 676 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R253J101t3_node235 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hsplit
  · have hr : 1 ≤ x 676 := by omega
    exact erdos1011_lp_n41_s10a5l5_R253J101t3_node256 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_node258 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 613)
    (hpath1 : 1 ≤ x 566)
    (hpath2 : 1 ≤ x 568)
    (hpath3 : 1 ≤ x 580)
    (hpath4 : 1 ≤ x 582)
    (hpath5 : 1 ≤ x 584)
    (hpath6 : 1 ≤ x 588)
    (hpath7 : 1 ≤ x 596)
    (hpath8 : 1 ≤ x 581)
    (hpath9 : 1 ≤ x 616)
    : False := by
  by_cases hsplit : x 644 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R253J101t3_node196 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hsplit
  · have hr : 1 ≤ x 644 := by omega
    exact erdos1011_lp_n41_s10a5l5_R253J101t3_node257 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_node259 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 613)
    (hpath1 : 1 ≤ x 566)
    (hpath2 : 1 ≤ x 568)
    (hpath3 : 1 ≤ x 580)
    (hpath4 : 1 ≤ x 582)
    (hpath5 : 1 ≤ x 584)
    (hpath6 : 1 ≤ x 588)
    (hpath7 : 1 ≤ x 596)
    (hpath8 : 1 ≤ x 581)
    : False := by
  by_cases hsplit : x 616 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R253J101t3_node159 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hsplit
  · have hr : 1 ≤ x 616 := by omega
    exact erdos1011_lp_n41_s10a5l5_R253J101t3_node258 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_node260 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 613)
    (hpath1 : 1 ≤ x 566)
    (hpath2 : 1 ≤ x 568)
    (hpath3 : 1 ≤ x 580)
    (hpath4 : 1 ≤ x 582)
    (hpath5 : 1 ≤ x 584)
    (hpath6 : 1 ≤ x 588)
    (hpath7 : 1 ≤ x 596)
    : False := by
  by_cases hsplit : x 581 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R253J101t3_node124 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hsplit
  · have hr : 1 ≤ x 581 := by omega
    exact erdos1011_lp_n41_s10a5l5_R253J101t3_node259 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_node261 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 613)
    (hpath1 : 1 ≤ x 566)
    (hpath2 : 1 ≤ x 568)
    (hpath3 : 1 ≤ x 580)
    (hpath4 : 1 ≤ x 582)
    (hpath5 : 1 ≤ x 584)
    (hpath6 : 1 ≤ x 588)
    : False := by
  by_cases hsplit : x 596 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R253J101t3_node123 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hsplit
  · have hr : 1 ≤ x 596 := by omega
    exact erdos1011_lp_n41_s10a5l5_R253J101t3_node260 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_node262 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 613)
    (hpath1 : 1 ≤ x 566)
    (hpath2 : 1 ≤ x 568)
    (hpath3 : 1 ≤ x 580)
    (hpath4 : 1 ≤ x 582)
    (hpath5 : 1 ≤ x 584)
    : False := by
  by_cases hsplit : x 588 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R253J101t3_node122 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 588 := by omega
    exact erdos1011_lp_n41_s10a5l5_R253J101t3_node261 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_node263 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 613)
    (hpath1 : 1 ≤ x 566)
    (hpath2 : 1 ≤ x 568)
    (hpath3 : 1 ≤ x 580)
    (hpath4 : 1 ≤ x 582)
    : False := by
  by_cases hsplit : x 584 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R253J101t3_node121 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 584 := by omega
    exact erdos1011_lp_n41_s10a5l5_R253J101t3_node262 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr


end ProofLab.Erdos1011N41
