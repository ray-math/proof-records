import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Tree16
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Tree17
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Tree4
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Tree41
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Tree7
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node336 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 549)
    (hpath1 : 1 ≤ x 550)
    (hpath2 : 1 ≤ x 552)
    (hpath3 : 1 ≤ x 553)
    (hpath4 : 1 ≤ x 556)
    (hpath5 : 1 ≤ x 557)
    (hpath6 : 1 ≤ x 558)
    (hpath7 : 1 ≤ x 613)
    : False := by
  by_cases hsplit : x 564 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node136 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hsplit
  · have hr : 1 ≤ x 564 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node335 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node337 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 549)
    (hpath1 : 1 ≤ x 550)
    (hpath2 : 1 ≤ x 552)
    (hpath3 : 1 ≤ x 553)
    (hpath4 : 1 ≤ x 556)
    (hpath5 : 1 ≤ x 557)
    (hpath6 : 1 ≤ x 558)
    : False := by
  by_cases hsplit : x 613 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node135 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hsplit
  · have hr : 1 ≤ x 613 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node336 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node338 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 549)
    (hpath1 : 1 ≤ x 550)
    (hpath2 : 1 ≤ x 552)
    (hpath3 : 1 ≤ x 553)
    (hpath4 : 1 ≤ x 556)
    (hpath5 : 1 ≤ x 557)
    : False := by
  by_cases hsplit : x 558 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node62 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 558 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node337 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node339 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 549)
    (hpath1 : 1 ≤ x 550)
    (hpath2 : 1 ≤ x 552)
    (hpath3 : 1 ≤ x 553)
    (hpath4 : 1 ≤ x 556)
    : False := by
  by_cases hsplit : x 557 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node61 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 557 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node338 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node340 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 549)
    (hpath1 : 1 ≤ x 550)
    (hpath2 : 1 ≤ x 552)
    (hpath3 : 1 ≤ x 553)
    : False := by
  by_cases hsplit : x 556 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node60 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 556 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node339 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node341 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 549)
    (hpath1 : 1 ≤ x 550)
    (hpath2 : 1 ≤ x 552)
    : False := by
  by_cases hsplit : x 553 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node59 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 553 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node340 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node342 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 549)
    (hpath1 : 1 ≤ x 550)
    : False := by
  by_cases hsplit : x 552 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node58 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 552 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node341 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node343 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 549)
    : False := by
  by_cases hsplit : x 550 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node37 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 550 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node342 x hrows hbounds hidx hpath0 hr

end ProofLab.Erdos1011N41
