import ProofLab.Erdos1011N41S10A5L5R125J101T3Tree0
import ProofLab.Erdos1011N41S10A5L5R125J101T3Tree1
import ProofLab.Erdos1011N41S10A5L5R125J101T3Tree2
import ProofLab.Erdos1011N41S10A5L5R125J101T3Tree3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J101t3_node32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 652)
    (hpath1 : 1 ≤ x 660)
    (hpath2 : 1 ≤ x 664)
    (hpath3 : 1 ≤ x 684)
    : False := by
  by_cases hsplit : x 692 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R125J101t3_node16 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 692 := by omega
    exact erdos1011_lp_n41_s10a5l5_R125J101t3_node31 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J101t3_node33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 652)
    (hpath1 : 1 ≤ x 660)
    (hpath2 : 1 ≤ x 664)
    : False := by
  by_cases hsplit : x 684 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R125J101t3_node11 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 684 := by omega
    exact erdos1011_lp_n41_s10a5l5_R125J101t3_node32 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J101t3_node34 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 652)
    (hpath1 : 1 ≤ x 660)
    : False := by
  by_cases hsplit : x 664 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R125J101t3_node8 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 664 := by omega
    exact erdos1011_lp_n41_s10a5l5_R125J101t3_node33 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J101t3_node35 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 652)
    : False := by
  by_cases hsplit : x 660 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R125J101t3_node7 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 660 := by omega
    exact erdos1011_lp_n41_s10a5l5_R125J101t3_node34 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J101t3_node36 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 652 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R125J101t3_node2 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 652 := by omega
    exact erdos1011_lp_n41_s10a5l5_R125J101t3_node35 x hrows hbounds hidx hr


end ProofLab.Erdos1011N41
