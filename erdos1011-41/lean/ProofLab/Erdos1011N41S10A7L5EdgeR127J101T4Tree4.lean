import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T4Tree0
import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T4Tree2
import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T4Tree3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t4_node32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 717)
    (hpath1 : 1 ≤ x 781)
    (hpath2 : 1 ≤ x 873)
    (hpath3 : 1 ≤ x 805)
    : False := by
  by_cases hsplit : x 653 ≤ 0
  · exact erdos1011_lp_n41_s10a7l5edge_R127J101t4_node20 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 653 := by omega
    exact erdos1011_lp_n41_s10a7l5edge_R127J101t4_node31 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t4_node33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 717)
    (hpath1 : 1 ≤ x 781)
    (hpath2 : 1 ≤ x 873)
    : False := by
  by_cases hsplit : x 805 ≤ 0
  · exact erdos1011_lp_n41_s10a7l5edge_R127J101t4_node19 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 805 := by omega
    exact erdos1011_lp_n41_s10a7l5edge_R127J101t4_node32 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t4_node34 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 717)
    (hpath1 : 1 ≤ x 781)
    : False := by
  by_cases hsplit : x 873 ≤ 0
  · exact erdos1011_lp_n41_s10a7l5edge_R127J101t4_node6 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 873 := by omega
    exact erdos1011_lp_n41_s10a7l5edge_R127J101t4_node33 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t4_node35 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 717)
    : False := by
  by_cases hsplit : x 781 ≤ 0
  · exact erdos1011_lp_n41_s10a7l5edge_R127J101t4_node3 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 781 := by omega
    exact erdos1011_lp_n41_s10a7l5edge_R127J101t4_node34 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t4_node36 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 717 ≤ 0
  · exact erdos1011_lp_n41_s10a7l5edge_R127J101t4_node2 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 717 := by omega
    exact erdos1011_lp_n41_s10a7l5edge_R127J101t4_node35 x hrows hbounds hidx hr


end ProofLab.Erdos1011N41
