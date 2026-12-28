import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Tree67
import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Tree68
import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Tree70

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node568 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 676 ≤ 0)
    (hpath1 : x 677 ≤ 0)
    (hpath2 : x 680 ≤ 0)
    (hpath3 : x 648 ≤ 0)
    (hpath4 : x 740 ≤ 0)
    (hpath5 : 1 ≤ x 741)
    (hpath6 : x 772 ≤ 0)
    (hpath7 : 1 ≤ x 1014)
    (hpath8 : 1 ≤ x 660)
    (hpath9 : 1 ≤ x 652)
    (hpath10 : 1 ≤ x 684)
    (hpath11 : 1 ≤ x 653)
    (hpath12 : 1 ≤ x 664)
    (hpath13 : 1 ≤ x 685)
    (hpath14 : 1 ≤ x 692)
    (hpath15 : 1 ≤ x 696)
    : False := by
  by_cases hsplit : x 716 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node546 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hsplit
  · have hr : 1 ≤ x 716 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node567 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node569 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 676 ≤ 0)
    (hpath1 : x 677 ≤ 0)
    (hpath2 : x 680 ≤ 0)
    (hpath3 : x 648 ≤ 0)
    (hpath4 : x 740 ≤ 0)
    (hpath5 : 1 ≤ x 741)
    (hpath6 : x 772 ≤ 0)
    (hpath7 : 1 ≤ x 1014)
    (hpath8 : 1 ≤ x 660)
    (hpath9 : 1 ≤ x 652)
    (hpath10 : 1 ≤ x 684)
    (hpath11 : 1 ≤ x 653)
    (hpath12 : 1 ≤ x 664)
    (hpath13 : 1 ≤ x 685)
    (hpath14 : 1 ≤ x 692)
    : False := by
  by_cases hsplit : x 696 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node545 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hsplit
  · have hr : 1 ≤ x 696 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node568 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node570 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 676 ≤ 0)
    (hpath1 : x 677 ≤ 0)
    (hpath2 : x 680 ≤ 0)
    (hpath3 : x 648 ≤ 0)
    (hpath4 : x 740 ≤ 0)
    (hpath5 : 1 ≤ x 741)
    (hpath6 : x 772 ≤ 0)
    (hpath7 : 1 ≤ x 1014)
    (hpath8 : 1 ≤ x 660)
    (hpath9 : 1 ≤ x 652)
    (hpath10 : 1 ≤ x 684)
    (hpath11 : 1 ≤ x 653)
    (hpath12 : 1 ≤ x 664)
    (hpath13 : 1 ≤ x 685)
    : False := by
  by_cases hsplit : x 692 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node544 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hsplit
  · have hr : 1 ≤ x 692 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node569 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node571 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 676 ≤ 0)
    (hpath1 : x 677 ≤ 0)
    (hpath2 : x 680 ≤ 0)
    (hpath3 : x 648 ≤ 0)
    (hpath4 : x 740 ≤ 0)
    (hpath5 : 1 ≤ x 741)
    (hpath6 : x 772 ≤ 0)
    (hpath7 : 1 ≤ x 1014)
    (hpath8 : 1 ≤ x 660)
    (hpath9 : 1 ≤ x 652)
    (hpath10 : 1 ≤ x 684)
    (hpath11 : 1 ≤ x 653)
    (hpath12 : 1 ≤ x 664)
    : False := by
  by_cases hsplit : x 685 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node543 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hsplit
  · have hr : 1 ≤ x 685 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node570 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node572 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 676 ≤ 0)
    (hpath1 : x 677 ≤ 0)
    (hpath2 : x 680 ≤ 0)
    (hpath3 : x 648 ≤ 0)
    (hpath4 : x 740 ≤ 0)
    (hpath5 : 1 ≤ x 741)
    (hpath6 : x 772 ≤ 0)
    (hpath7 : 1 ≤ x 1014)
    (hpath8 : 1 ≤ x 660)
    (hpath9 : 1 ≤ x 652)
    (hpath10 : 1 ≤ x 684)
    (hpath11 : 1 ≤ x 653)
    : False := by
  by_cases hsplit : x 664 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node542 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hsplit
  · have hr : 1 ≤ x 664 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node571 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node573 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 676 ≤ 0)
    (hpath1 : x 677 ≤ 0)
    (hpath2 : x 680 ≤ 0)
    (hpath3 : x 648 ≤ 0)
    (hpath4 : x 740 ≤ 0)
    (hpath5 : 1 ≤ x 741)
    (hpath6 : x 772 ≤ 0)
    (hpath7 : 1 ≤ x 1014)
    (hpath8 : 1 ≤ x 660)
    (hpath9 : 1 ≤ x 652)
    (hpath10 : 1 ≤ x 684)
    : False := by
  by_cases hsplit : x 653 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node541 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hsplit
  · have hr : 1 ≤ x 653 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node572 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node574 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 676 ≤ 0)
    (hpath1 : x 677 ≤ 0)
    (hpath2 : x 680 ≤ 0)
    (hpath3 : x 648 ≤ 0)
    (hpath4 : x 740 ≤ 0)
    (hpath5 : 1 ≤ x 741)
    (hpath6 : x 772 ≤ 0)
    (hpath7 : 1 ≤ x 1014)
    (hpath8 : 1 ≤ x 660)
    (hpath9 : 1 ≤ x 652)
    : False := by
  by_cases hsplit : x 684 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node540 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hsplit
  · have hr : 1 ≤ x 684 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node573 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node575 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 676 ≤ 0)
    (hpath1 : x 677 ≤ 0)
    (hpath2 : x 680 ≤ 0)
    (hpath3 : x 648 ≤ 0)
    (hpath4 : x 740 ≤ 0)
    (hpath5 : 1 ≤ x 741)
    (hpath6 : x 772 ≤ 0)
    (hpath7 : 1 ≤ x 1014)
    (hpath8 : 1 ≤ x 660)
    : False := by
  by_cases hsplit : x 652 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node539 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hsplit
  · have hr : 1 ≤ x 652 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node574 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hr


end ProofLab.Erdos1011N41
