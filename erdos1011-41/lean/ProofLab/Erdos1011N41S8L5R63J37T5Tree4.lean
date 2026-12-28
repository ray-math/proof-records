import ProofLab.Erdos1011N41S8L5R63J37T5Tree1
import ProofLab.Erdos1011N41S8L5R63J37T5Tree3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t5_node32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 5, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 5, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 201)
    (hpath1 : 1 ≤ x 204)
    (hpath2 : 1 ≤ x 205)
    (hpath3 : 1 ≤ x 212)
    : False := by
  by_cases hsplit : x 229 ≤ 0
  · exact erdos1011_lp_n41_s8l5_R63J37t5_node30 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 229 := by omega
    exact erdos1011_lp_n41_s8l5_R63J37t5_node31 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t5_node33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 5, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 5, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 201)
    (hpath1 : 1 ≤ x 204)
    (hpath2 : 1 ≤ x 205)
    : False := by
  by_cases hsplit : x 212 ≤ 0
  · exact erdos1011_lp_n41_s8l5_R63J37t5_node15 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 212 := by omega
    exact erdos1011_lp_n41_s8l5_R63J37t5_node32 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t5_node34 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 5, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 5, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 201)
    (hpath1 : 1 ≤ x 204)
    : False := by
  by_cases hsplit : x 205 ≤ 0
  · exact erdos1011_lp_n41_s8l5_R63J37t5_node12 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 205 := by omega
    exact erdos1011_lp_n41_s8l5_R63J37t5_node33 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t5_node35 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 5, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 5, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 201)
    : False := by
  by_cases hsplit : x 204 ≤ 0
  · exact erdos1011_lp_n41_s8l5_R63J37t5_node11 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 204 := by omega
    exact erdos1011_lp_n41_s8l5_R63J37t5_node34 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t5_node36 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 5, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 5, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 201 ≤ 0
  · exact erdos1011_lp_n41_s8l5_R63J37t5_node8 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 201 := by omega
    exact erdos1011_lp_n41_s8l5_R63J37t5_node35 x hrows hbounds hidx hr


end ProofLab.Erdos1011N41
