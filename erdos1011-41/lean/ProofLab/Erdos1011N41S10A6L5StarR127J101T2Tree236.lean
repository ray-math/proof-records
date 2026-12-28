import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Tree232
import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Tree233
import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Tree235

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node1888 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 676)
    (hpath1 : x 996 ≤ 0)
    (hpath2 : 1 ≤ x 772)
    (hpath3 : x 750 ≤ 0)
    (hpath4 : 1 ≤ x 756)
    (hpath5 : 1 ≤ x 884)
    (hpath6 : 1 ≤ x 741)
    (hpath7 : 1 ≤ x 744)
    (hpath8 : 1 ≤ x 745)
    (hpath9 : 1 ≤ x 760)
    (hpath10 : 1 ≤ x 869)
    (hpath11 : 1 ≤ x 872)
    (hpath12 : 1 ≤ x 873)
    (hpath13 : 1 ≤ x 888)
    : False := by
  by_cases hsplit : x 997 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node1870 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hsplit
  · have hr : 1 ≤ x 997 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node1887 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node1889 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 676)
    (hpath1 : x 996 ≤ 0)
    (hpath2 : 1 ≤ x 772)
    (hpath3 : x 750 ≤ 0)
    (hpath4 : 1 ≤ x 756)
    (hpath5 : 1 ≤ x 884)
    (hpath6 : 1 ≤ x 741)
    (hpath7 : 1 ≤ x 744)
    (hpath8 : 1 ≤ x 745)
    (hpath9 : 1 ≤ x 760)
    (hpath10 : 1 ≤ x 869)
    (hpath11 : 1 ≤ x 872)
    (hpath12 : 1 ≤ x 873)
    : False := by
  by_cases hsplit : x 888 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node1869 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hsplit
  · have hr : 1 ≤ x 888 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node1888 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node1890 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 676)
    (hpath1 : x 996 ≤ 0)
    (hpath2 : 1 ≤ x 772)
    (hpath3 : x 750 ≤ 0)
    (hpath4 : 1 ≤ x 756)
    (hpath5 : 1 ≤ x 884)
    (hpath6 : 1 ≤ x 741)
    (hpath7 : 1 ≤ x 744)
    (hpath8 : 1 ≤ x 745)
    (hpath9 : 1 ≤ x 760)
    (hpath10 : 1 ≤ x 869)
    (hpath11 : 1 ≤ x 872)
    : False := by
  by_cases hsplit : x 873 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node1868 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hsplit
  · have hr : 1 ≤ x 873 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node1889 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node1891 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 676)
    (hpath1 : x 996 ≤ 0)
    (hpath2 : 1 ≤ x 772)
    (hpath3 : x 750 ≤ 0)
    (hpath4 : 1 ≤ x 756)
    (hpath5 : 1 ≤ x 884)
    (hpath6 : 1 ≤ x 741)
    (hpath7 : 1 ≤ x 744)
    (hpath8 : 1 ≤ x 745)
    (hpath9 : 1 ≤ x 760)
    (hpath10 : 1 ≤ x 869)
    : False := by
  by_cases hsplit : x 872 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node1867 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hsplit
  · have hr : 1 ≤ x 872 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node1890 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node1892 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 676)
    (hpath1 : x 996 ≤ 0)
    (hpath2 : 1 ≤ x 772)
    (hpath3 : x 750 ≤ 0)
    (hpath4 : 1 ≤ x 756)
    (hpath5 : 1 ≤ x 884)
    (hpath6 : 1 ≤ x 741)
    (hpath7 : 1 ≤ x 744)
    (hpath8 : 1 ≤ x 745)
    (hpath9 : 1 ≤ x 760)
    : False := by
  by_cases hsplit : x 869 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node1866 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hsplit
  · have hr : 1 ≤ x 869 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node1891 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node1893 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 676)
    (hpath1 : x 996 ≤ 0)
    (hpath2 : 1 ≤ x 772)
    (hpath3 : x 750 ≤ 0)
    (hpath4 : 1 ≤ x 756)
    (hpath5 : 1 ≤ x 884)
    (hpath6 : 1 ≤ x 741)
    (hpath7 : 1 ≤ x 744)
    (hpath8 : 1 ≤ x 745)
    : False := by
  by_cases hsplit : x 760 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node1865 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hsplit
  · have hr : 1 ≤ x 760 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node1892 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node1894 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 676)
    (hpath1 : x 996 ≤ 0)
    (hpath2 : 1 ≤ x 772)
    (hpath3 : x 750 ≤ 0)
    (hpath4 : 1 ≤ x 756)
    (hpath5 : 1 ≤ x 884)
    (hpath6 : 1 ≤ x 741)
    (hpath7 : 1 ≤ x 744)
    : False := by
  by_cases hsplit : x 745 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node1864 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hsplit
  · have hr : 1 ≤ x 745 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node1893 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node1895 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 676)
    (hpath1 : x 996 ≤ 0)
    (hpath2 : 1 ≤ x 772)
    (hpath3 : x 750 ≤ 0)
    (hpath4 : 1 ≤ x 756)
    (hpath5 : 1 ≤ x 884)
    (hpath6 : 1 ≤ x 741)
    : False := by
  by_cases hsplit : x 744 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node1863 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hsplit
  · have hr : 1 ≤ x 744 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node1894 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hr


end ProofLab.Erdos1011N41
