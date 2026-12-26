import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Tree10
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Tree11
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Tree12
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Tree14
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Tree15
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Tree23

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_node192 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 648)
    (hpath1 : 1 ≤ x 649)
    (hpath2 : 1 ≤ x 652)
    (hpath3 : 1 ≤ x 660)
    (hpath4 : 1 ≤ x 664)
    (hpath5 : 1 ≤ x 677)
    : False := by
  by_cases hsplit : x 676 ≤ 0
  · exact erdos1011_lp_s10a6l5star_R127J101t3_node126 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 676 := by omega
    exact erdos1011_lp_s10a6l5star_R127J101t3_node191 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_node193 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 648)
    (hpath1 : 1 ≤ x 649)
    (hpath2 : 1 ≤ x 652)
    (hpath3 : 1 ≤ x 660)
    (hpath4 : 1 ≤ x 664)
    : False := by
  by_cases hsplit : x 677 ≤ 0
  · exact erdos1011_lp_s10a6l5star_R127J101t3_node115 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 677 := by omega
    exact erdos1011_lp_s10a6l5star_R127J101t3_node192 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_node194 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 648)
    (hpath1 : 1 ≤ x 649)
    (hpath2 : 1 ≤ x 652)
    (hpath3 : 1 ≤ x 660)
    : False := by
  by_cases hsplit : x 664 ≤ 0
  · exact erdos1011_lp_s10a6l5star_R127J101t3_node100 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 664 := by omega
    exact erdos1011_lp_s10a6l5star_R127J101t3_node193 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_node195 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 648)
    (hpath1 : 1 ≤ x 649)
    (hpath2 : 1 ≤ x 652)
    : False := by
  by_cases hsplit : x 660 ≤ 0
  · exact erdos1011_lp_s10a6l5star_R127J101t3_node99 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 660 := by omega
    exact erdos1011_lp_s10a6l5star_R127J101t3_node194 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_node196 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 648)
    (hpath1 : 1 ≤ x 649)
    : False := by
  by_cases hsplit : x 652 ≤ 0
  · exact erdos1011_lp_s10a6l5star_R127J101t3_node88 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 652 := by omega
    exact erdos1011_lp_s10a6l5star_R127J101t3_node195 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_node197 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 648)
    : False := by
  by_cases hsplit : x 649 ≤ 0
  · exact erdos1011_lp_s10a6l5star_R127J101t3_node83 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 649 := by omega
    exact erdos1011_lp_s10a6l5star_R127J101t3_node196 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_node198 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 648 ≤ 0
  · exact erdos1011_lp_s10a6l5star_R127J101t3_node82 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 648 := by omega
    exact erdos1011_lp_s10a6l5star_R127J101t3_node197 x hrows hbounds hidx hr

