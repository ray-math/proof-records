import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Tree17
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Tree20
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Tree40
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node328 (x : Nat → Int)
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
    (hpath8 : 1 ≤ x 564)
    (hpath9 : 1 ≤ x 566)
    (hpath10 : 1 ≤ x 568)
    (hpath11 : 1 ≤ x 580)
    (hpath12 : 1 ≤ x 581)
    (hpath13 : 1 ≤ x 582)
    (hpath14 : 1 ≤ x 584)
    (hpath15 : 1 ≤ x 588)
    : False := by
  by_cases hsplit : x 652 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node160 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hsplit
  · have hr : 1 ≤ x 652 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node327 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node329 (x : Nat → Int)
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
    (hpath8 : 1 ≤ x 564)
    (hpath9 : 1 ≤ x 566)
    (hpath10 : 1 ≤ x 568)
    (hpath11 : 1 ≤ x 580)
    (hpath12 : 1 ≤ x 581)
    (hpath13 : 1 ≤ x 582)
    (hpath14 : 1 ≤ x 584)
    : False := by
  by_cases hsplit : x 588 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node143 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hsplit
  · have hr : 1 ≤ x 588 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node328 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node330 (x : Nat → Int)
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
    (hpath8 : 1 ≤ x 564)
    (hpath9 : 1 ≤ x 566)
    (hpath10 : 1 ≤ x 568)
    (hpath11 : 1 ≤ x 580)
    (hpath12 : 1 ≤ x 581)
    (hpath13 : 1 ≤ x 582)
    : False := by
  by_cases hsplit : x 584 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node142 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hsplit
  · have hr : 1 ≤ x 584 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node329 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node331 (x : Nat → Int)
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
    (hpath8 : 1 ≤ x 564)
    (hpath9 : 1 ≤ x 566)
    (hpath10 : 1 ≤ x 568)
    (hpath11 : 1 ≤ x 580)
    (hpath12 : 1 ≤ x 581)
    : False := by
  by_cases hsplit : x 582 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node141 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hsplit
  · have hr : 1 ≤ x 582 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node330 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node332 (x : Nat → Int)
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
    (hpath8 : 1 ≤ x 564)
    (hpath9 : 1 ≤ x 566)
    (hpath10 : 1 ≤ x 568)
    (hpath11 : 1 ≤ x 580)
    : False := by
  by_cases hsplit : x 581 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node140 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hsplit
  · have hr : 1 ≤ x 581 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node331 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node333 (x : Nat → Int)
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
    (hpath8 : 1 ≤ x 564)
    (hpath9 : 1 ≤ x 566)
    (hpath10 : 1 ≤ x 568)
    : False := by
  by_cases hsplit : x 580 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node139 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hsplit
  · have hr : 1 ≤ x 580 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node332 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node334 (x : Nat → Int)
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
    (hpath8 : 1 ≤ x 564)
    (hpath9 : 1 ≤ x 566)
    : False := by
  by_cases hsplit : x 568 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node138 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hsplit
  · have hr : 1 ≤ x 568 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node333 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node335 (x : Nat → Int)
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
    (hpath8 : 1 ≤ x 564)
    : False := by
  by_cases hsplit : x 566 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node137 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hsplit
  · have hr : 1 ≤ x 566 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node334 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hr

end ProofLab.Erdos1011N41
