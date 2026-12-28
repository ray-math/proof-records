import ProofLab.Erdos1011N41S10A5L5R253J101T2Tree10
import ProofLab.Erdos1011N41S10A5L5R253J101T2Tree8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t2_node88 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 870 ≤ 0)
    (hpath1 : x 740 ≤ 0)
    (hpath2 : x 748 ≤ 0)
    (hpath3 : x 628 ≤ 0)
    (hpath4 : x 630 ≤ 0)
    (hpath5 : x 1006 ≤ 0)
    (hpath6 : x 884 ≤ 0)
    (hpath7 : x 756 ≤ 0)
    (hpath8 : 1 ≤ x 613)
    (hpath9 : x 616 ≤ 0)
    (hpath10 : 1 ≤ x 566)
    (hpath11 : 1 ≤ x 580)
    (hpath12 : 1 ≤ x 582)
    (hpath13 : 1 ≤ x 588)
    (hpath14 : 1 ≤ x 596)
    (hpath15 : 1 ≤ x 644)
    (hpath16 : 1 ≤ x 676)
    : False := by
  by_cases hsplit : x 872 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R253J101t2_node86 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hsplit
  · have hr : 1 ≤ x 872 := by omega
    exact erdos1011_lp_n41_s10a5l5_R253J101t2_node87 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t2_node89 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 870 ≤ 0)
    (hpath1 : x 740 ≤ 0)
    (hpath2 : x 748 ≤ 0)
    (hpath3 : x 628 ≤ 0)
    (hpath4 : x 630 ≤ 0)
    (hpath5 : x 1006 ≤ 0)
    (hpath6 : x 884 ≤ 0)
    (hpath7 : x 756 ≤ 0)
    (hpath8 : 1 ≤ x 613)
    (hpath9 : x 616 ≤ 0)
    (hpath10 : 1 ≤ x 566)
    (hpath11 : 1 ≤ x 580)
    (hpath12 : 1 ≤ x 582)
    (hpath13 : 1 ≤ x 588)
    (hpath14 : 1 ≤ x 596)
    (hpath15 : 1 ≤ x 644)
    : False := by
  by_cases hsplit : x 676 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R253J101t2_node83 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hsplit
  · have hr : 1 ≤ x 676 := by omega
    exact erdos1011_lp_n41_s10a5l5_R253J101t2_node88 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t2_node90 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 870 ≤ 0)
    (hpath1 : x 740 ≤ 0)
    (hpath2 : x 748 ≤ 0)
    (hpath3 : x 628 ≤ 0)
    (hpath4 : x 630 ≤ 0)
    (hpath5 : x 1006 ≤ 0)
    (hpath6 : x 884 ≤ 0)
    (hpath7 : x 756 ≤ 0)
    (hpath8 : 1 ≤ x 613)
    (hpath9 : x 616 ≤ 0)
    (hpath10 : 1 ≤ x 566)
    (hpath11 : 1 ≤ x 580)
    (hpath12 : 1 ≤ x 582)
    (hpath13 : 1 ≤ x 588)
    (hpath14 : 1 ≤ x 596)
    : False := by
  by_cases hsplit : x 644 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R253J101t2_node82 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hsplit
  · have hr : 1 ≤ x 644 := by omega
    exact erdos1011_lp_n41_s10a5l5_R253J101t2_node89 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t2_node91 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 870 ≤ 0)
    (hpath1 : x 740 ≤ 0)
    (hpath2 : x 748 ≤ 0)
    (hpath3 : x 628 ≤ 0)
    (hpath4 : x 630 ≤ 0)
    (hpath5 : x 1006 ≤ 0)
    (hpath6 : x 884 ≤ 0)
    (hpath7 : x 756 ≤ 0)
    (hpath8 : 1 ≤ x 613)
    (hpath9 : x 616 ≤ 0)
    (hpath10 : 1 ≤ x 566)
    (hpath11 : 1 ≤ x 580)
    (hpath12 : 1 ≤ x 582)
    (hpath13 : 1 ≤ x 588)
    : False := by
  by_cases hsplit : x 596 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R253J101t2_node69 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hsplit
  · have hr : 1 ≤ x 596 := by omega
    exact erdos1011_lp_n41_s10a5l5_R253J101t2_node90 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t2_node92 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 870 ≤ 0)
    (hpath1 : x 740 ≤ 0)
    (hpath2 : x 748 ≤ 0)
    (hpath3 : x 628 ≤ 0)
    (hpath4 : x 630 ≤ 0)
    (hpath5 : x 1006 ≤ 0)
    (hpath6 : x 884 ≤ 0)
    (hpath7 : x 756 ≤ 0)
    (hpath8 : 1 ≤ x 613)
    (hpath9 : x 616 ≤ 0)
    (hpath10 : 1 ≤ x 566)
    (hpath11 : 1 ≤ x 580)
    (hpath12 : 1 ≤ x 582)
    : False := by
  by_cases hsplit : x 588 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R253J101t2_node68 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hsplit
  · have hr : 1 ≤ x 588 := by omega
    exact erdos1011_lp_n41_s10a5l5_R253J101t2_node91 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t2_node93 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 870 ≤ 0)
    (hpath1 : x 740 ≤ 0)
    (hpath2 : x 748 ≤ 0)
    (hpath3 : x 628 ≤ 0)
    (hpath4 : x 630 ≤ 0)
    (hpath5 : x 1006 ≤ 0)
    (hpath6 : x 884 ≤ 0)
    (hpath7 : x 756 ≤ 0)
    (hpath8 : 1 ≤ x 613)
    (hpath9 : x 616 ≤ 0)
    (hpath10 : 1 ≤ x 566)
    (hpath11 : 1 ≤ x 580)
    : False := by
  by_cases hsplit : x 582 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R253J101t2_node67 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hsplit
  · have hr : 1 ≤ x 582 := by omega
    exact erdos1011_lp_n41_s10a5l5_R253J101t2_node92 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t2_node94 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 870 ≤ 0)
    (hpath1 : x 740 ≤ 0)
    (hpath2 : x 748 ≤ 0)
    (hpath3 : x 628 ≤ 0)
    (hpath4 : x 630 ≤ 0)
    (hpath5 : x 1006 ≤ 0)
    (hpath6 : x 884 ≤ 0)
    (hpath7 : x 756 ≤ 0)
    (hpath8 : 1 ≤ x 613)
    (hpath9 : x 616 ≤ 0)
    (hpath10 : 1 ≤ x 566)
    : False := by
  by_cases hsplit : x 580 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R253J101t2_node66 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hsplit
  · have hr : 1 ≤ x 580 := by omega
    exact erdos1011_lp_n41_s10a5l5_R253J101t2_node93 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t2_node95 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 870 ≤ 0)
    (hpath1 : x 740 ≤ 0)
    (hpath2 : x 748 ≤ 0)
    (hpath3 : x 628 ≤ 0)
    (hpath4 : x 630 ≤ 0)
    (hpath5 : x 1006 ≤ 0)
    (hpath6 : x 884 ≤ 0)
    (hpath7 : x 756 ≤ 0)
    (hpath8 : 1 ≤ x 613)
    (hpath9 : x 616 ≤ 0)
    : False := by
  by_cases hsplit : x 566 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R253J101t2_node65 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hsplit
  · have hr : 1 ≤ x 566 := by omega
    exact erdos1011_lp_n41_s10a5l5_R253J101t2_node94 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hr


end ProofLab.Erdos1011N41
