import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Tree21
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Tree23
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Tree25
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Tree26

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_node216 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 68)
    (hpath1 : 1 ≤ x 3)
    (hpath2 : 1 ≤ x 57)
    (hpath3 : 1 ≤ x 14)
    : False := by
  by_cases hsplit : x 7 ≤ 0
  · exact erdos1011_lp_s10a5l5_R127J101t3_node212 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 7 := by omega
    exact erdos1011_lp_s10a5l5_R127J101t3_node215 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_node217 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 68)
    (hpath1 : 1 ≤ x 3)
    (hpath2 : 1 ≤ x 57)
    : False := by
  by_cases hsplit : x 14 ≤ 0
  · exact erdos1011_lp_s10a5l5_R127J101t3_node207 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 14 := by omega
    exact erdos1011_lp_s10a5l5_R127J101t3_node216 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_node218 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 68)
    (hpath1 : 1 ≤ x 3)
    : False := by
  by_cases hsplit : x 57 ≤ 0
  · exact erdos1011_lp_s10a5l5_R127J101t3_node204 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 57 := by omega
    exact erdos1011_lp_s10a5l5_R127J101t3_node217 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_node219 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 68)
    : False := by
  by_cases hsplit : x 3 ≤ 0
  · exact erdos1011_lp_s10a5l5_R127J101t3_node185 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 3 := by omega
    exact erdos1011_lp_s10a5l5_R127J101t3_node218 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_node220 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 68 ≤ 0
  · exact erdos1011_lp_s10a5l5_R127J101t3_node168 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 68 := by omega
    exact erdos1011_lp_s10a5l5_R127J101t3_node219 x hrows hbounds hidx hr

