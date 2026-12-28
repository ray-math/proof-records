import ProofLab.Erdos1011N41S10A5L5R127J101T3Tree122
import ProofLab.Erdos1011N41S10A5L5R127J101T3Tree139
import ProofLab.Erdos1011N41S10A5L5R127J101T3Tree172
import ProofLab.Erdos1011N41S10A5L5R127J101T3Tree175
import ProofLab.Erdos1011N41S10A5L5R127J101T3Tree179
import ProofLab.Erdos1011N41S10A5L5R127J101T3Tree184

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_node1480 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 68)
    (hpath1 : 1 ≤ x 3)
    (hpath2 : 1 ≤ x 57)
    (hpath3 : 1 ≤ x 14)
    : False := by
  by_cases hsplit : x 7 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R127J101t3_node1432 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 7 := by omega
    exact erdos1011_lp_n41_s10a5l5_R127J101t3_node1479 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_node1481 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 68)
    (hpath1 : 1 ≤ x 3)
    (hpath2 : 1 ≤ x 57)
    : False := by
  by_cases hsplit : x 14 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R127J101t3_node1401 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 14 := by omega
    exact erdos1011_lp_n41_s10a5l5_R127J101t3_node1480 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_node1482 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 68)
    (hpath1 : 1 ≤ x 3)
    : False := by
  by_cases hsplit : x 57 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R127J101t3_node1376 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 57 := by omega
    exact erdos1011_lp_n41_s10a5l5_R127J101t3_node1481 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_node1483 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 68)
    : False := by
  by_cases hsplit : x 3 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R127J101t3_node1115 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 3 := by omega
    exact erdos1011_lp_n41_s10a5l5_R127J101t3_node1482 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_node1484 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 68 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R127J101t3_node982 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 68 := by omega
    exact erdos1011_lp_n41_s10a5l5_R127J101t3_node1483 x hrows hbounds hidx hr


end ProofLab.Erdos1011N41
