import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Tree200
import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Tree240
import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Tree241

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node1936 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 676)
    (hpath1 : 1 ≤ x 996)
    (hpath2 : 1 ≤ x 648)
    (hpath3 : 1 ≤ x 649)
    : False := by
  by_cases hsplit : x 652 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node1926 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 652 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node1935 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node1937 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 676)
    (hpath1 : 1 ≤ x 996)
    (hpath2 : 1 ≤ x 648)
    : False := by
  by_cases hsplit : x 649 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node1925 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 649 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node1936 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node1938 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 676)
    (hpath1 : 1 ≤ x 996)
    : False := by
  by_cases hsplit : x 648 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node1924 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 648 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node1937 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node1939 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 676)
    : False := by
  by_cases hsplit : x 996 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node1921 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 996 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node1938 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node1940 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 676 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node1600 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 676 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node1939 x hrows hbounds hidx hr


end ProofLab.Erdos1011N41
