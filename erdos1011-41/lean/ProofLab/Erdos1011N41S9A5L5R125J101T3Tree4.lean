import ProofLab.Erdos1011N41S9A5L5R125J101T3Tree0
import ProofLab.Erdos1011N41S9A5L5R125J101T3Tree1
import ProofLab.Erdos1011N41S9A5L5R125J101T3Tree3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J101t3_node32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 332)
    (hpath1 : 1 ≤ x 334)
    (hpath2 : 1 ≤ x 344)
    (hpath3 : 1 ≤ x 340)
    (hpath4 : 1 ≤ x 396)
    (hpath5 : 1 ≤ x 390)
    (hpath6 : 1 ≤ x 398)
    (hpath7 : 1 ≤ x 333)
    : False := by
  by_cases hsplit : x 342 ≤ 0
  · exact erdos1011_lp_n41_s9a5l5_R125J101t3_node12 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hsplit
  · have hr : 1 ≤ x 342 := by omega
    exact erdos1011_lp_n41_s9a5l5_R125J101t3_node31 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J101t3_node33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 332)
    (hpath1 : 1 ≤ x 334)
    (hpath2 : 1 ≤ x 344)
    (hpath3 : 1 ≤ x 340)
    (hpath4 : 1 ≤ x 396)
    (hpath5 : 1 ≤ x 390)
    (hpath6 : 1 ≤ x 398)
    : False := by
  by_cases hsplit : x 333 ≤ 0
  · exact erdos1011_lp_n41_s9a5l5_R125J101t3_node11 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hsplit
  · have hr : 1 ≤ x 333 := by omega
    exact erdos1011_lp_n41_s9a5l5_R125J101t3_node32 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J101t3_node34 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 332)
    (hpath1 : 1 ≤ x 334)
    (hpath2 : 1 ≤ x 344)
    (hpath3 : 1 ≤ x 340)
    (hpath4 : 1 ≤ x 396)
    (hpath5 : 1 ≤ x 390)
    : False := by
  by_cases hsplit : x 398 ≤ 0
  · exact erdos1011_lp_n41_s9a5l5_R125J101t3_node10 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 398 := by omega
    exact erdos1011_lp_n41_s9a5l5_R125J101t3_node33 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J101t3_node35 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 332)
    (hpath1 : 1 ≤ x 334)
    (hpath2 : 1 ≤ x 344)
    (hpath3 : 1 ≤ x 340)
    (hpath4 : 1 ≤ x 396)
    : False := by
  by_cases hsplit : x 390 ≤ 0
  · exact erdos1011_lp_n41_s9a5l5_R125J101t3_node9 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 390 := by omega
    exact erdos1011_lp_n41_s9a5l5_R125J101t3_node34 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J101t3_node36 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 332)
    (hpath1 : 1 ≤ x 334)
    (hpath2 : 1 ≤ x 344)
    (hpath3 : 1 ≤ x 340)
    : False := by
  by_cases hsplit : x 396 ≤ 0
  · exact erdos1011_lp_n41_s9a5l5_R125J101t3_node8 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 396 := by omega
    exact erdos1011_lp_n41_s9a5l5_R125J101t3_node35 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J101t3_node37 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 332)
    (hpath1 : 1 ≤ x 334)
    (hpath2 : 1 ≤ x 344)
    : False := by
  by_cases hsplit : x 340 ≤ 0
  · exact erdos1011_lp_n41_s9a5l5_R125J101t3_node3 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 340 := by omega
    exact erdos1011_lp_n41_s9a5l5_R125J101t3_node36 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J101t3_node38 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 332)
    (hpath1 : 1 ≤ x 334)
    : False := by
  by_cases hsplit : x 344 ≤ 0
  · exact erdos1011_lp_n41_s9a5l5_R125J101t3_node2 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 344 := by omega
    exact erdos1011_lp_n41_s9a5l5_R125J101t3_node37 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J101t3_node39 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 332)
    : False := by
  by_cases hsplit : x 334 ≤ 0
  · exact erdos1011_lp_n41_s9a5l5_R125J101t3_node1 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 334 := by omega
    exact erdos1011_lp_n41_s9a5l5_R125J101t3_node38 x hrows hbounds hidx hpath0 hr


end ProofLab.Erdos1011N41
