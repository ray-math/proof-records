import ProofLab.Erdos1011N41S9A5L5R127J101T4Tree0
import ProofLab.Erdos1011N41S9A5L5R127J101T4Tree1
import ProofLab.Erdos1011N41S9A5L5R127J101T4Tree2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t4_node24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 325)
    (hpath1 : 1 ≤ x 328)
    (hpath2 : 1 ≤ x 329)
    (hpath3 : 1 ≤ x 340)
    (hpath4 : 1 ≤ x 344)
    (hpath5 : 1 ≤ x 396)
    (hpath6 : 1 ≤ x 326)
    (hpath7 : 1 ≤ x 357)
    : False := by
  by_cases hsplit : x 332 ≤ 0
  · exact erdos1011_lp_n41_s9a5l5_R127J101t4_node20 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hsplit
  · have hr : 1 ≤ x 332 := by omega
    exact erdos1011_lp_n41_s9a5l5_R127J101t4_node23 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t4_node25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 325)
    (hpath1 : 1 ≤ x 328)
    (hpath2 : 1 ≤ x 329)
    (hpath3 : 1 ≤ x 340)
    (hpath4 : 1 ≤ x 344)
    (hpath5 : 1 ≤ x 396)
    (hpath6 : 1 ≤ x 326)
    : False := by
  by_cases hsplit : x 357 ≤ 0
  · exact erdos1011_lp_n41_s9a5l5_R127J101t4_node19 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hsplit
  · have hr : 1 ≤ x 357 := by omega
    exact erdos1011_lp_n41_s9a5l5_R127J101t4_node24 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t4_node26 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 325)
    (hpath1 : 1 ≤ x 328)
    (hpath2 : 1 ≤ x 329)
    (hpath3 : 1 ≤ x 340)
    (hpath4 : 1 ≤ x 344)
    (hpath5 : 1 ≤ x 396)
    : False := by
  by_cases hsplit : x 326 ≤ 0
  · exact erdos1011_lp_n41_s9a5l5_R127J101t4_node14 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 326 := by omega
    exact erdos1011_lp_n41_s9a5l5_R127J101t4_node25 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t4_node27 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 325)
    (hpath1 : 1 ≤ x 328)
    (hpath2 : 1 ≤ x 329)
    (hpath3 : 1 ≤ x 340)
    (hpath4 : 1 ≤ x 344)
    : False := by
  by_cases hsplit : x 396 ≤ 0
  · exact erdos1011_lp_n41_s9a5l5_R127J101t4_node13 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 396 := by omega
    exact erdos1011_lp_n41_s9a5l5_R127J101t4_node26 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t4_node28 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 325)
    (hpath1 : 1 ≤ x 328)
    (hpath2 : 1 ≤ x 329)
    (hpath3 : 1 ≤ x 340)
    : False := by
  by_cases hsplit : x 344 ≤ 0
  · exact erdos1011_lp_n41_s9a5l5_R127J101t4_node6 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 344 := by omega
    exact erdos1011_lp_n41_s9a5l5_R127J101t4_node27 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t4_node29 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 325)
    (hpath1 : 1 ≤ x 328)
    (hpath2 : 1 ≤ x 329)
    : False := by
  by_cases hsplit : x 340 ≤ 0
  · exact erdos1011_lp_n41_s9a5l5_R127J101t4_node5 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 340 := by omega
    exact erdos1011_lp_n41_s9a5l5_R127J101t4_node28 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t4_node30 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 325)
    (hpath1 : 1 ≤ x 328)
    : False := by
  by_cases hsplit : x 329 ≤ 0
  · exact erdos1011_lp_n41_s9a5l5_R127J101t4_node4 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 329 := by omega
    exact erdos1011_lp_n41_s9a5l5_R127J101t4_node29 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t4_node31 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 325)
    : False := by
  by_cases hsplit : x 328 ≤ 0
  · exact erdos1011_lp_n41_s9a5l5_R127J101t4_node3 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 328 := by omega
    exact erdos1011_lp_n41_s9a5l5_R127J101t4_node30 x hrows hbounds hidx hpath0 hr


end ProofLab.Erdos1011N41
