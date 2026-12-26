import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T6R127J101T6Tree0
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T6R127J101T6Tree3

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t6_node32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 6, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 6, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 684)
    (hpath1 : 1 ≤ x 692)
    : False := by
  by_cases hsplit : x 758 ≤ 0
  · exact erdos1011_lp_s10a6l5star_R127J101t6_node4 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 758 := by omega
    exact erdos1011_lp_s10a6l5star_R127J101t6_node31 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t6_node33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 6, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 6, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 684)
    : False := by
  by_cases hsplit : x 692 ≤ 0
  · exact erdos1011_lp_s10a6l5star_R127J101t6_node3 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 692 := by omega
    exact erdos1011_lp_s10a6l5star_R127J101t6_node32 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t6_node34 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 6, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 6, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 684 ≤ 0
  · exact erdos1011_lp_s10a6l5star_R127J101t6_node0 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 684 := by omega
    exact erdos1011_lp_s10a6l5star_R127J101t6_node33 x hrows hbounds hidx hr

