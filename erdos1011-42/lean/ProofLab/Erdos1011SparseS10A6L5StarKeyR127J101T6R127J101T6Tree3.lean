import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T6R127J101T6Tree0
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T6R127J101T6Tree1
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T6R127J101T6Tree2

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t6_node24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 6, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 6, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 684)
    (hpath1 : 1 ≤ x 692)
    (hpath2 : 1 ≤ x 758)
    (hpath3 : 1 ≤ x 812)
    (hpath4 : 1 ≤ x 820)
    (hpath5 : 1 ≤ x 886)
    (hpath6 : 1 ≤ x 940)
    (hpath7 : 1 ≤ x 948)
    (hpath8 : 1 ≤ x 1014)
    (hpath9 : 1 ≤ x 648)
    : False := by
  by_cases hsplit : x 649 ≤ 0
  · exact erdos1011_lp_s10a6l5star_R127J101t6_node12 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hsplit
  · have hr : 1 ≤ x 649 := by omega
    exact erdos1011_lp_s10a6l5star_R127J101t6_node23 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t6_node25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 6, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 6, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 684)
    (hpath1 : 1 ≤ x 692)
    (hpath2 : 1 ≤ x 758)
    (hpath3 : 1 ≤ x 812)
    (hpath4 : 1 ≤ x 820)
    (hpath5 : 1 ≤ x 886)
    (hpath6 : 1 ≤ x 940)
    (hpath7 : 1 ≤ x 948)
    (hpath8 : 1 ≤ x 1014)
    : False := by
  by_cases hsplit : x 648 ≤ 0
  · exact erdos1011_lp_s10a6l5star_R127J101t6_node11 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hsplit
  · have hr : 1 ≤ x 648 := by omega
    exact erdos1011_lp_s10a6l5star_R127J101t6_node24 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t6_node26 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 6, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 6, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 684)
    (hpath1 : 1 ≤ x 692)
    (hpath2 : 1 ≤ x 758)
    (hpath3 : 1 ≤ x 812)
    (hpath4 : 1 ≤ x 820)
    (hpath5 : 1 ≤ x 886)
    (hpath6 : 1 ≤ x 940)
    (hpath7 : 1 ≤ x 948)
    : False := by
  by_cases hsplit : x 1014 ≤ 0
  · exact erdos1011_lp_s10a6l5star_R127J101t6_node10 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hsplit
  · have hr : 1 ≤ x 1014 := by omega
    exact erdos1011_lp_s10a6l5star_R127J101t6_node25 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t6_node27 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 6, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 6, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 684)
    (hpath1 : 1 ≤ x 692)
    (hpath2 : 1 ≤ x 758)
    (hpath3 : 1 ≤ x 812)
    (hpath4 : 1 ≤ x 820)
    (hpath5 : 1 ≤ x 886)
    (hpath6 : 1 ≤ x 940)
    : False := by
  by_cases hsplit : x 948 ≤ 0
  · exact erdos1011_lp_s10a6l5star_R127J101t6_node9 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hsplit
  · have hr : 1 ≤ x 948 := by omega
    exact erdos1011_lp_s10a6l5star_R127J101t6_node26 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t6_node28 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 6, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 6, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 684)
    (hpath1 : 1 ≤ x 692)
    (hpath2 : 1 ≤ x 758)
    (hpath3 : 1 ≤ x 812)
    (hpath4 : 1 ≤ x 820)
    (hpath5 : 1 ≤ x 886)
    : False := by
  by_cases hsplit : x 940 ≤ 0
  · exact erdos1011_lp_s10a6l5star_R127J101t6_node8 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 940 := by omega
    exact erdos1011_lp_s10a6l5star_R127J101t6_node27 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t6_node29 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 6, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 6, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 684)
    (hpath1 : 1 ≤ x 692)
    (hpath2 : 1 ≤ x 758)
    (hpath3 : 1 ≤ x 812)
    (hpath4 : 1 ≤ x 820)
    : False := by
  by_cases hsplit : x 886 ≤ 0
  · exact erdos1011_lp_s10a6l5star_R127J101t6_node7 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 886 := by omega
    exact erdos1011_lp_s10a6l5star_R127J101t6_node28 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t6_node30 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 6, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 6, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 684)
    (hpath1 : 1 ≤ x 692)
    (hpath2 : 1 ≤ x 758)
    (hpath3 : 1 ≤ x 812)
    : False := by
  by_cases hsplit : x 820 ≤ 0
  · exact erdos1011_lp_s10a6l5star_R127J101t6_node6 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 820 := by omega
    exact erdos1011_lp_s10a6l5star_R127J101t6_node29 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t6_node31 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 6, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 6, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 684)
    (hpath1 : 1 ≤ x 692)
    (hpath2 : 1 ≤ x 758)
    : False := by
  by_cases hsplit : x 812 ≤ 0
  · exact erdos1011_lp_s10a6l5star_R127J101t6_node5 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 812 := by omega
    exact erdos1011_lp_s10a6l5star_R127J101t6_node30 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

