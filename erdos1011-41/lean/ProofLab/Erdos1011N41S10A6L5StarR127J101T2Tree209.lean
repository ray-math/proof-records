import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Tree207
import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Tree208

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node1672 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 676)
    (hpath1 : x 996 ≤ 0)
    (hpath2 : x 772 ≤ 0)
    (hpath3 : x 756 ≤ 0)
    (hpath4 : x 660 ≤ 0)
    (hpath5 : x 884 ≤ 0)
    (hpath6 : 1 ≤ x 648)
    (hpath7 : x 1006 ≤ 0)
    (hpath8 : 1 ≤ x 1029)
    (hpath9 : x 758 ≤ 0)
    (hpath10 : x 652 ≤ 0)
    (hpath11 : 1 ≤ x 654)
    (hpath12 : x 2060 ≤ 0)
    (hpath13 : 1 ≤ x 653)
    (hpath14 : 1 ≤ x 741)
    (hpath15 : 1 ≤ x 749)
    (hpath16 : 1 ≤ x 773)
    (hpath17 : 1 ≤ x 781)
    (hpath18 : 1 ≤ x 869)
    (hpath19 : 1 ≤ x 877)
    (hpath20 : 1 ≤ x 901)
    (hpath21 : 1 ≤ x 909)
    (hpath22 : 1 ≤ x 997)
    : False := by
  by_cases hsplit : x 1005 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node1670 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hpath21 hpath22 hsplit
  · have hr : 1 ≤ x 1005 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node1671 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hpath21 hpath22 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node1673 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 676)
    (hpath1 : x 996 ≤ 0)
    (hpath2 : x 772 ≤ 0)
    (hpath3 : x 756 ≤ 0)
    (hpath4 : x 660 ≤ 0)
    (hpath5 : x 884 ≤ 0)
    (hpath6 : 1 ≤ x 648)
    (hpath7 : x 1006 ≤ 0)
    (hpath8 : 1 ≤ x 1029)
    (hpath9 : x 758 ≤ 0)
    (hpath10 : x 652 ≤ 0)
    (hpath11 : 1 ≤ x 654)
    (hpath12 : x 2060 ≤ 0)
    (hpath13 : 1 ≤ x 653)
    (hpath14 : 1 ≤ x 741)
    (hpath15 : 1 ≤ x 749)
    (hpath16 : 1 ≤ x 773)
    (hpath17 : 1 ≤ x 781)
    (hpath18 : 1 ≤ x 869)
    (hpath19 : 1 ≤ x 877)
    (hpath20 : 1 ≤ x 901)
    (hpath21 : 1 ≤ x 909)
    : False := by
  by_cases hsplit : x 997 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node1669 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hpath21 hsplit
  · have hr : 1 ≤ x 997 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node1672 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hpath21 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node1674 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 676)
    (hpath1 : x 996 ≤ 0)
    (hpath2 : x 772 ≤ 0)
    (hpath3 : x 756 ≤ 0)
    (hpath4 : x 660 ≤ 0)
    (hpath5 : x 884 ≤ 0)
    (hpath6 : 1 ≤ x 648)
    (hpath7 : x 1006 ≤ 0)
    (hpath8 : 1 ≤ x 1029)
    (hpath9 : x 758 ≤ 0)
    (hpath10 : x 652 ≤ 0)
    (hpath11 : 1 ≤ x 654)
    (hpath12 : x 2060 ≤ 0)
    (hpath13 : 1 ≤ x 653)
    (hpath14 : 1 ≤ x 741)
    (hpath15 : 1 ≤ x 749)
    (hpath16 : 1 ≤ x 773)
    (hpath17 : 1 ≤ x 781)
    (hpath18 : 1 ≤ x 869)
    (hpath19 : 1 ≤ x 877)
    (hpath20 : 1 ≤ x 901)
    : False := by
  by_cases hsplit : x 909 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node1668 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hsplit
  · have hr : 1 ≤ x 909 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node1673 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node1675 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 676)
    (hpath1 : x 996 ≤ 0)
    (hpath2 : x 772 ≤ 0)
    (hpath3 : x 756 ≤ 0)
    (hpath4 : x 660 ≤ 0)
    (hpath5 : x 884 ≤ 0)
    (hpath6 : 1 ≤ x 648)
    (hpath7 : x 1006 ≤ 0)
    (hpath8 : 1 ≤ x 1029)
    (hpath9 : x 758 ≤ 0)
    (hpath10 : x 652 ≤ 0)
    (hpath11 : 1 ≤ x 654)
    (hpath12 : x 2060 ≤ 0)
    (hpath13 : 1 ≤ x 653)
    (hpath14 : 1 ≤ x 741)
    (hpath15 : 1 ≤ x 749)
    (hpath16 : 1 ≤ x 773)
    (hpath17 : 1 ≤ x 781)
    (hpath18 : 1 ≤ x 869)
    (hpath19 : 1 ≤ x 877)
    : False := by
  by_cases hsplit : x 901 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node1667 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hsplit
  · have hr : 1 ≤ x 901 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node1674 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node1676 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 676)
    (hpath1 : x 996 ≤ 0)
    (hpath2 : x 772 ≤ 0)
    (hpath3 : x 756 ≤ 0)
    (hpath4 : x 660 ≤ 0)
    (hpath5 : x 884 ≤ 0)
    (hpath6 : 1 ≤ x 648)
    (hpath7 : x 1006 ≤ 0)
    (hpath8 : 1 ≤ x 1029)
    (hpath9 : x 758 ≤ 0)
    (hpath10 : x 652 ≤ 0)
    (hpath11 : 1 ≤ x 654)
    (hpath12 : x 2060 ≤ 0)
    (hpath13 : 1 ≤ x 653)
    (hpath14 : 1 ≤ x 741)
    (hpath15 : 1 ≤ x 749)
    (hpath16 : 1 ≤ x 773)
    (hpath17 : 1 ≤ x 781)
    (hpath18 : 1 ≤ x 869)
    : False := by
  by_cases hsplit : x 877 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node1666 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hsplit
  · have hr : 1 ≤ x 877 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node1675 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node1677 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 676)
    (hpath1 : x 996 ≤ 0)
    (hpath2 : x 772 ≤ 0)
    (hpath3 : x 756 ≤ 0)
    (hpath4 : x 660 ≤ 0)
    (hpath5 : x 884 ≤ 0)
    (hpath6 : 1 ≤ x 648)
    (hpath7 : x 1006 ≤ 0)
    (hpath8 : 1 ≤ x 1029)
    (hpath9 : x 758 ≤ 0)
    (hpath10 : x 652 ≤ 0)
    (hpath11 : 1 ≤ x 654)
    (hpath12 : x 2060 ≤ 0)
    (hpath13 : 1 ≤ x 653)
    (hpath14 : 1 ≤ x 741)
    (hpath15 : 1 ≤ x 749)
    (hpath16 : 1 ≤ x 773)
    (hpath17 : 1 ≤ x 781)
    : False := by
  by_cases hsplit : x 869 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node1665 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hsplit
  · have hr : 1 ≤ x 869 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node1676 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node1678 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 676)
    (hpath1 : x 996 ≤ 0)
    (hpath2 : x 772 ≤ 0)
    (hpath3 : x 756 ≤ 0)
    (hpath4 : x 660 ≤ 0)
    (hpath5 : x 884 ≤ 0)
    (hpath6 : 1 ≤ x 648)
    (hpath7 : x 1006 ≤ 0)
    (hpath8 : 1 ≤ x 1029)
    (hpath9 : x 758 ≤ 0)
    (hpath10 : x 652 ≤ 0)
    (hpath11 : 1 ≤ x 654)
    (hpath12 : x 2060 ≤ 0)
    (hpath13 : 1 ≤ x 653)
    (hpath14 : 1 ≤ x 741)
    (hpath15 : 1 ≤ x 749)
    (hpath16 : 1 ≤ x 773)
    : False := by
  by_cases hsplit : x 781 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node1664 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hsplit
  · have hr : 1 ≤ x 781 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node1677 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node1679 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 676)
    (hpath1 : x 996 ≤ 0)
    (hpath2 : x 772 ≤ 0)
    (hpath3 : x 756 ≤ 0)
    (hpath4 : x 660 ≤ 0)
    (hpath5 : x 884 ≤ 0)
    (hpath6 : 1 ≤ x 648)
    (hpath7 : x 1006 ≤ 0)
    (hpath8 : 1 ≤ x 1029)
    (hpath9 : x 758 ≤ 0)
    (hpath10 : x 652 ≤ 0)
    (hpath11 : 1 ≤ x 654)
    (hpath12 : x 2060 ≤ 0)
    (hpath13 : 1 ≤ x 653)
    (hpath14 : 1 ≤ x 741)
    (hpath15 : 1 ≤ x 749)
    : False := by
  by_cases hsplit : x 773 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node1663 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hsplit
  · have hr : 1 ≤ x 773 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node1678 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hr


end ProofLab.Erdos1011N41
