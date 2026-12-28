import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Tree12
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Tree16
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Tree22
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Tree24
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Tree25
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node208 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 520)
    (hpath1 : 1 ≤ x 548)
    (hpath2 : 1 ≤ x 552)
    (hpath3 : 1 ≤ x 564)
    (hpath4 : 1 ≤ x 568)
    (hpath5 : 1 ≤ x 648)
    (hpath6 : 1 ≤ x 678)
    (hpath7 : 1 ≤ x 680)
    : False := by
  by_cases hsplit : x 684 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node202 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hsplit
  · have hr : 1 ≤ x 684 := by omega
    exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node207 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node209 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 520)
    (hpath1 : 1 ≤ x 548)
    (hpath2 : 1 ≤ x 552)
    (hpath3 : 1 ≤ x 564)
    (hpath4 : 1 ≤ x 568)
    (hpath5 : 1 ≤ x 648)
    (hpath6 : 1 ≤ x 678)
    : False := by
  by_cases hsplit : x 680 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node195 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hsplit
  · have hr : 1 ≤ x 680 := by omega
    exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node208 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node210 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 520)
    (hpath1 : 1 ≤ x 548)
    (hpath2 : 1 ≤ x 552)
    (hpath3 : 1 ≤ x 564)
    (hpath4 : 1 ≤ x 568)
    (hpath5 : 1 ≤ x 648)
    : False := by
  by_cases hsplit : x 678 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node182 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 678 := by omega
    exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node209 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node211 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 520)
    (hpath1 : 1 ≤ x 548)
    (hpath2 : 1 ≤ x 552)
    (hpath3 : 1 ≤ x 564)
    (hpath4 : 1 ≤ x 568)
    : False := by
  by_cases hsplit : x 648 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node135 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 648 := by omega
    exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node210 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node212 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 520)
    (hpath1 : 1 ≤ x 548)
    (hpath2 : 1 ≤ x 552)
    (hpath3 : 1 ≤ x 564)
    : False := by
  by_cases hsplit : x 568 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node100 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 568 := by omega
    exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node211 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node213 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 520)
    (hpath1 : 1 ≤ x 548)
    (hpath2 : 1 ≤ x 552)
    : False := by
  by_cases hsplit : x 564 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node99 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 564 := by omega
    exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node212 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node214 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 520)
    (hpath1 : 1 ≤ x 548)
    : False := by
  by_cases hsplit : x 552 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node98 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 552 := by omega
    exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node213 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node215 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 520)
    : False := by
  by_cases hsplit : x 548 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node97 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 548 := by omega
    exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node214 x hrows hbounds hidx hpath0 hr

end ProofLab.Erdos1011N41
