import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T5R127J101T5Tree1
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T5R127J101T5Tree3

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t5_node32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 5, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 5, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 648)
    (hpath1 : 1 ≤ x 649)
    : False := by
  by_cases hsplit : x 652 ≤ 0
  · exact erdos1011_lp_s10a6l5star_R127J101t5_node10 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 652 := by omega
    exact erdos1011_lp_s10a6l5star_R127J101t5_node31 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t5_node33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 5, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 5, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 648)
    : False := by
  by_cases hsplit : x 649 ≤ 0
  · exact erdos1011_lp_s10a6l5star_R127J101t5_node9 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 649 := by omega
    exact erdos1011_lp_s10a6l5star_R127J101t5_node32 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t5_node34 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 5, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 5, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 648 ≤ 0
  · exact erdos1011_lp_s10a6l5star_R127J101t5_node8 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 648 := by omega
    exact erdos1011_lp_s10a6l5star_R127J101t5_node33 x hrows hbounds hidx hr

