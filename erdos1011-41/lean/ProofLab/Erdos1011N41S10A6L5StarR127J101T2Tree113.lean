import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Tree111
import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Tree112

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node904 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 676 ≤ 0)
    (hpath1 : x 677 ≤ 0)
    (hpath2 : 1 ≤ x 680)
    (hpath3 : 1 ≤ x 684)
    (hpath4 : x 708 ≤ 0)
    (hpath5 : 1 ≤ x 837)
    (hpath6 : x 965 ≤ 0)
    (hpath7 : x 948 ≤ 0)
    (hpath8 : 1 ≤ x 652)
    (hpath9 : 1 ≤ x 741)
    (hpath10 : 1 ≤ x 772)
    (hpath11 : 1 ≤ x 773)
    (hpath12 : 1 ≤ x 788)
    (hpath13 : 1 ≤ x 804)
    (hpath14 : 1 ≤ x 805)
    (hpath15 : 1 ≤ x 820)
    (hpath16 : 1 ≤ x 836)
    : False := by
  by_cases hsplit : x 740 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node902 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hsplit
  · have hr : 1 ≤ x 740 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node903 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node905 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 676 ≤ 0)
    (hpath1 : x 677 ≤ 0)
    (hpath2 : 1 ≤ x 680)
    (hpath3 : 1 ≤ x 684)
    (hpath4 : x 708 ≤ 0)
    (hpath5 : 1 ≤ x 837)
    (hpath6 : x 965 ≤ 0)
    (hpath7 : x 948 ≤ 0)
    (hpath8 : 1 ≤ x 652)
    (hpath9 : 1 ≤ x 741)
    (hpath10 : 1 ≤ x 772)
    (hpath11 : 1 ≤ x 773)
    (hpath12 : 1 ≤ x 788)
    (hpath13 : 1 ≤ x 804)
    (hpath14 : 1 ≤ x 805)
    (hpath15 : 1 ≤ x 820)
    : False := by
  by_cases hsplit : x 836 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node901 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hsplit
  · have hr : 1 ≤ x 836 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node904 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node906 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 676 ≤ 0)
    (hpath1 : x 677 ≤ 0)
    (hpath2 : 1 ≤ x 680)
    (hpath3 : 1 ≤ x 684)
    (hpath4 : x 708 ≤ 0)
    (hpath5 : 1 ≤ x 837)
    (hpath6 : x 965 ≤ 0)
    (hpath7 : x 948 ≤ 0)
    (hpath8 : 1 ≤ x 652)
    (hpath9 : 1 ≤ x 741)
    (hpath10 : 1 ≤ x 772)
    (hpath11 : 1 ≤ x 773)
    (hpath12 : 1 ≤ x 788)
    (hpath13 : 1 ≤ x 804)
    (hpath14 : 1 ≤ x 805)
    : False := by
  by_cases hsplit : x 820 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node900 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hsplit
  · have hr : 1 ≤ x 820 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node905 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node907 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 676 ≤ 0)
    (hpath1 : x 677 ≤ 0)
    (hpath2 : 1 ≤ x 680)
    (hpath3 : 1 ≤ x 684)
    (hpath4 : x 708 ≤ 0)
    (hpath5 : 1 ≤ x 837)
    (hpath6 : x 965 ≤ 0)
    (hpath7 : x 948 ≤ 0)
    (hpath8 : 1 ≤ x 652)
    (hpath9 : 1 ≤ x 741)
    (hpath10 : 1 ≤ x 772)
    (hpath11 : 1 ≤ x 773)
    (hpath12 : 1 ≤ x 788)
    (hpath13 : 1 ≤ x 804)
    : False := by
  by_cases hsplit : x 805 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node899 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hsplit
  · have hr : 1 ≤ x 805 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node906 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node908 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 676 ≤ 0)
    (hpath1 : x 677 ≤ 0)
    (hpath2 : 1 ≤ x 680)
    (hpath3 : 1 ≤ x 684)
    (hpath4 : x 708 ≤ 0)
    (hpath5 : 1 ≤ x 837)
    (hpath6 : x 965 ≤ 0)
    (hpath7 : x 948 ≤ 0)
    (hpath8 : 1 ≤ x 652)
    (hpath9 : 1 ≤ x 741)
    (hpath10 : 1 ≤ x 772)
    (hpath11 : 1 ≤ x 773)
    (hpath12 : 1 ≤ x 788)
    : False := by
  by_cases hsplit : x 804 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node898 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hsplit
  · have hr : 1 ≤ x 804 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node907 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node909 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 676 ≤ 0)
    (hpath1 : x 677 ≤ 0)
    (hpath2 : 1 ≤ x 680)
    (hpath3 : 1 ≤ x 684)
    (hpath4 : x 708 ≤ 0)
    (hpath5 : 1 ≤ x 837)
    (hpath6 : x 965 ≤ 0)
    (hpath7 : x 948 ≤ 0)
    (hpath8 : 1 ≤ x 652)
    (hpath9 : 1 ≤ x 741)
    (hpath10 : 1 ≤ x 772)
    (hpath11 : 1 ≤ x 773)
    : False := by
  by_cases hsplit : x 788 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node897 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hsplit
  · have hr : 1 ≤ x 788 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node908 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node910 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 676 ≤ 0)
    (hpath1 : x 677 ≤ 0)
    (hpath2 : 1 ≤ x 680)
    (hpath3 : 1 ≤ x 684)
    (hpath4 : x 708 ≤ 0)
    (hpath5 : 1 ≤ x 837)
    (hpath6 : x 965 ≤ 0)
    (hpath7 : x 948 ≤ 0)
    (hpath8 : 1 ≤ x 652)
    (hpath9 : 1 ≤ x 741)
    (hpath10 : 1 ≤ x 772)
    : False := by
  by_cases hsplit : x 773 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node896 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hsplit
  · have hr : 1 ≤ x 773 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node909 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node911 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 676 ≤ 0)
    (hpath1 : x 677 ≤ 0)
    (hpath2 : 1 ≤ x 680)
    (hpath3 : 1 ≤ x 684)
    (hpath4 : x 708 ≤ 0)
    (hpath5 : 1 ≤ x 837)
    (hpath6 : x 965 ≤ 0)
    (hpath7 : x 948 ≤ 0)
    (hpath8 : 1 ≤ x 652)
    (hpath9 : 1 ≤ x 741)
    : False := by
  by_cases hsplit : x 772 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node895 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hsplit
  · have hr : 1 ≤ x 772 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node910 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hr


end ProofLab.Erdos1011N41
