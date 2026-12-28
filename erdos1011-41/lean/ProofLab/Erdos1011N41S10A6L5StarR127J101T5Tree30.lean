import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Tree22
import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Tree23
import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Tree29

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_node240 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 648)
    (hpath1 : 1 ≤ x 649)
    (hpath2 : 1 ≤ x 652)
    (hpath3 : 1 ≤ x 660)
    (hpath4 : 1 ≤ x 664)
    (hpath5 : 1 ≤ x 677)
    (hpath6 : 1 ≤ x 676)
    (hpath7 : 1 ≤ x 780)
    (hpath8 : 1 ≤ x 788)
    (hpath9 : 1 ≤ x 916)
    (hpath10 : 1 ≤ x 908)
    (hpath11 : 1 ≤ x 1036)
    (hpath12 : 1 ≤ x 1044)
    (hpath13 : 1 ≤ x 654)
    (hpath14 : 1 ≤ x 653)
    (hpath15 : 1 ≤ x 662)
    : False := by
  by_cases hsplit : x 741 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t5_node184 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hsplit
  · have hr : 1 ≤ x 741 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t5_node239 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_node241 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 648)
    (hpath1 : 1 ≤ x 649)
    (hpath2 : 1 ≤ x 652)
    (hpath3 : 1 ≤ x 660)
    (hpath4 : 1 ≤ x 664)
    (hpath5 : 1 ≤ x 677)
    (hpath6 : 1 ≤ x 676)
    (hpath7 : 1 ≤ x 780)
    (hpath8 : 1 ≤ x 788)
    (hpath9 : 1 ≤ x 916)
    (hpath10 : 1 ≤ x 908)
    (hpath11 : 1 ≤ x 1036)
    (hpath12 : 1 ≤ x 1044)
    (hpath13 : 1 ≤ x 654)
    (hpath14 : 1 ≤ x 653)
    : False := by
  by_cases hsplit : x 662 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t5_node183 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hsplit
  · have hr : 1 ≤ x 662 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t5_node240 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_node242 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 648)
    (hpath1 : 1 ≤ x 649)
    (hpath2 : 1 ≤ x 652)
    (hpath3 : 1 ≤ x 660)
    (hpath4 : 1 ≤ x 664)
    (hpath5 : 1 ≤ x 677)
    (hpath6 : 1 ≤ x 676)
    (hpath7 : 1 ≤ x 780)
    (hpath8 : 1 ≤ x 788)
    (hpath9 : 1 ≤ x 916)
    (hpath10 : 1 ≤ x 908)
    (hpath11 : 1 ≤ x 1036)
    (hpath12 : 1 ≤ x 1044)
    (hpath13 : 1 ≤ x 654)
    : False := by
  by_cases hsplit : x 653 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t5_node182 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hsplit
  · have hr : 1 ≤ x 653 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t5_node241 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_node243 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 648)
    (hpath1 : 1 ≤ x 649)
    (hpath2 : 1 ≤ x 652)
    (hpath3 : 1 ≤ x 660)
    (hpath4 : 1 ≤ x 664)
    (hpath5 : 1 ≤ x 677)
    (hpath6 : 1 ≤ x 676)
    (hpath7 : 1 ≤ x 780)
    (hpath8 : 1 ≤ x 788)
    (hpath9 : 1 ≤ x 916)
    (hpath10 : 1 ≤ x 908)
    (hpath11 : 1 ≤ x 1036)
    (hpath12 : 1 ≤ x 1044)
    : False := by
  by_cases hsplit : x 654 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t5_node181 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hsplit
  · have hr : 1 ≤ x 654 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t5_node242 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_node244 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 648)
    (hpath1 : 1 ≤ x 649)
    (hpath2 : 1 ≤ x 652)
    (hpath3 : 1 ≤ x 660)
    (hpath4 : 1 ≤ x 664)
    (hpath5 : 1 ≤ x 677)
    (hpath6 : 1 ≤ x 676)
    (hpath7 : 1 ≤ x 780)
    (hpath8 : 1 ≤ x 788)
    (hpath9 : 1 ≤ x 916)
    (hpath10 : 1 ≤ x 908)
    (hpath11 : 1 ≤ x 1036)
    : False := by
  by_cases hsplit : x 1044 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t5_node180 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hsplit
  · have hr : 1 ≤ x 1044 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t5_node243 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_node245 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 648)
    (hpath1 : 1 ≤ x 649)
    (hpath2 : 1 ≤ x 652)
    (hpath3 : 1 ≤ x 660)
    (hpath4 : 1 ≤ x 664)
    (hpath5 : 1 ≤ x 677)
    (hpath6 : 1 ≤ x 676)
    (hpath7 : 1 ≤ x 780)
    (hpath8 : 1 ≤ x 788)
    (hpath9 : 1 ≤ x 916)
    (hpath10 : 1 ≤ x 908)
    : False := by
  by_cases hsplit : x 1036 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t5_node179 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hsplit
  · have hr : 1 ≤ x 1036 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t5_node244 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_node246 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 648)
    (hpath1 : 1 ≤ x 649)
    (hpath2 : 1 ≤ x 652)
    (hpath3 : 1 ≤ x 660)
    (hpath4 : 1 ≤ x 664)
    (hpath5 : 1 ≤ x 677)
    (hpath6 : 1 ≤ x 676)
    (hpath7 : 1 ≤ x 780)
    (hpath8 : 1 ≤ x 788)
    (hpath9 : 1 ≤ x 916)
    : False := by
  by_cases hsplit : x 908 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t5_node178 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hsplit
  · have hr : 1 ≤ x 908 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t5_node245 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_node247 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 648)
    (hpath1 : 1 ≤ x 649)
    (hpath2 : 1 ≤ x 652)
    (hpath3 : 1 ≤ x 660)
    (hpath4 : 1 ≤ x 664)
    (hpath5 : 1 ≤ x 677)
    (hpath6 : 1 ≤ x 676)
    (hpath7 : 1 ≤ x 780)
    (hpath8 : 1 ≤ x 788)
    : False := by
  by_cases hsplit : x 916 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t5_node177 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hsplit
  · have hr : 1 ≤ x 916 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t5_node246 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hr


end ProofLab.Erdos1011N41
