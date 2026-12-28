import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Tree4
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Tree5
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node48 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 520)
    (hpath1 : x 548 ≤ 0)
    (hpath2 : x 676 ≤ 0)
    (hpath3 : x 614 ≤ 0)
    (hpath4 : x 613 ≤ 0)
    (hpath5 : x 616 ≤ 0)
    (hpath6 : x 628 ≤ 0)
    (hpath7 : x 552 ≤ 0)
    (hpath8 : x 684 ≤ 0)
    (hpath9 : x 644 ≤ 0)
    (hpath10 : x 646 ≤ 0)
    (hpath11 : 1 ≤ x 517)
    (hpath12 : 1 ≤ x 521)
    (hpath13 : x 645 ≤ 0)
    (hpath14 : 1 ≤ x 518)
    (hpath15 : 1 ≤ x 524)
    (hpath16 : 1 ≤ x 525)
    (hpath17 : 1 ≤ x 526)
    (hpath18 : 1 ≤ x 550)
    (hpath19 : 1 ≤ x 556)
    (hpath20 : 1 ≤ x 558)
    : False := by
  by_cases hsplit : x 566 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node46 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hsplit
  · have hr : 1 ≤ x 566 := by omega
    exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node47 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node49 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 520)
    (hpath1 : x 548 ≤ 0)
    (hpath2 : x 676 ≤ 0)
    (hpath3 : x 614 ≤ 0)
    (hpath4 : x 613 ≤ 0)
    (hpath5 : x 616 ≤ 0)
    (hpath6 : x 628 ≤ 0)
    (hpath7 : x 552 ≤ 0)
    (hpath8 : x 684 ≤ 0)
    (hpath9 : x 644 ≤ 0)
    (hpath10 : x 646 ≤ 0)
    (hpath11 : 1 ≤ x 517)
    (hpath12 : 1 ≤ x 521)
    (hpath13 : x 645 ≤ 0)
    (hpath14 : 1 ≤ x 518)
    (hpath15 : 1 ≤ x 524)
    (hpath16 : 1 ≤ x 525)
    (hpath17 : 1 ≤ x 526)
    (hpath18 : 1 ≤ x 550)
    (hpath19 : 1 ≤ x 556)
    : False := by
  by_cases hsplit : x 558 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node45 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hsplit
  · have hr : 1 ≤ x 558 := by omega
    exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node48 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node50 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 520)
    (hpath1 : x 548 ≤ 0)
    (hpath2 : x 676 ≤ 0)
    (hpath3 : x 614 ≤ 0)
    (hpath4 : x 613 ≤ 0)
    (hpath5 : x 616 ≤ 0)
    (hpath6 : x 628 ≤ 0)
    (hpath7 : x 552 ≤ 0)
    (hpath8 : x 684 ≤ 0)
    (hpath9 : x 644 ≤ 0)
    (hpath10 : x 646 ≤ 0)
    (hpath11 : 1 ≤ x 517)
    (hpath12 : 1 ≤ x 521)
    (hpath13 : x 645 ≤ 0)
    (hpath14 : 1 ≤ x 518)
    (hpath15 : 1 ≤ x 524)
    (hpath16 : 1 ≤ x 525)
    (hpath17 : 1 ≤ x 526)
    (hpath18 : 1 ≤ x 550)
    : False := by
  by_cases hsplit : x 556 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node44 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hsplit
  · have hr : 1 ≤ x 556 := by omega
    exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node49 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node51 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 520)
    (hpath1 : x 548 ≤ 0)
    (hpath2 : x 676 ≤ 0)
    (hpath3 : x 614 ≤ 0)
    (hpath4 : x 613 ≤ 0)
    (hpath5 : x 616 ≤ 0)
    (hpath6 : x 628 ≤ 0)
    (hpath7 : x 552 ≤ 0)
    (hpath8 : x 684 ≤ 0)
    (hpath9 : x 644 ≤ 0)
    (hpath10 : x 646 ≤ 0)
    (hpath11 : 1 ≤ x 517)
    (hpath12 : 1 ≤ x 521)
    (hpath13 : x 645 ≤ 0)
    (hpath14 : 1 ≤ x 518)
    (hpath15 : 1 ≤ x 524)
    (hpath16 : 1 ≤ x 525)
    (hpath17 : 1 ≤ x 526)
    : False := by
  by_cases hsplit : x 550 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node43 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hsplit
  · have hr : 1 ≤ x 550 := by omega
    exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node50 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node52 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 520)
    (hpath1 : x 548 ≤ 0)
    (hpath2 : x 676 ≤ 0)
    (hpath3 : x 614 ≤ 0)
    (hpath4 : x 613 ≤ 0)
    (hpath5 : x 616 ≤ 0)
    (hpath6 : x 628 ≤ 0)
    (hpath7 : x 552 ≤ 0)
    (hpath8 : x 684 ≤ 0)
    (hpath9 : x 644 ≤ 0)
    (hpath10 : x 646 ≤ 0)
    (hpath11 : 1 ≤ x 517)
    (hpath12 : 1 ≤ x 521)
    (hpath13 : x 645 ≤ 0)
    (hpath14 : 1 ≤ x 518)
    (hpath15 : 1 ≤ x 524)
    (hpath16 : 1 ≤ x 525)
    : False := by
  by_cases hsplit : x 526 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node42 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hsplit
  · have hr : 1 ≤ x 526 := by omega
    exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node51 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node53 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 520)
    (hpath1 : x 548 ≤ 0)
    (hpath2 : x 676 ≤ 0)
    (hpath3 : x 614 ≤ 0)
    (hpath4 : x 613 ≤ 0)
    (hpath5 : x 616 ≤ 0)
    (hpath6 : x 628 ≤ 0)
    (hpath7 : x 552 ≤ 0)
    (hpath8 : x 684 ≤ 0)
    (hpath9 : x 644 ≤ 0)
    (hpath10 : x 646 ≤ 0)
    (hpath11 : 1 ≤ x 517)
    (hpath12 : 1 ≤ x 521)
    (hpath13 : x 645 ≤ 0)
    (hpath14 : 1 ≤ x 518)
    (hpath15 : 1 ≤ x 524)
    : False := by
  by_cases hsplit : x 525 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node41 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hsplit
  · have hr : 1 ≤ x 525 := by omega
    exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node52 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node54 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 520)
    (hpath1 : x 548 ≤ 0)
    (hpath2 : x 676 ≤ 0)
    (hpath3 : x 614 ≤ 0)
    (hpath4 : x 613 ≤ 0)
    (hpath5 : x 616 ≤ 0)
    (hpath6 : x 628 ≤ 0)
    (hpath7 : x 552 ≤ 0)
    (hpath8 : x 684 ≤ 0)
    (hpath9 : x 644 ≤ 0)
    (hpath10 : x 646 ≤ 0)
    (hpath11 : 1 ≤ x 517)
    (hpath12 : 1 ≤ x 521)
    (hpath13 : x 645 ≤ 0)
    (hpath14 : 1 ≤ x 518)
    : False := by
  by_cases hsplit : x 524 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node40 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hsplit
  · have hr : 1 ≤ x 524 := by omega
    exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node53 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node55 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 520)
    (hpath1 : x 548 ≤ 0)
    (hpath2 : x 676 ≤ 0)
    (hpath3 : x 614 ≤ 0)
    (hpath4 : x 613 ≤ 0)
    (hpath5 : x 616 ≤ 0)
    (hpath6 : x 628 ≤ 0)
    (hpath7 : x 552 ≤ 0)
    (hpath8 : x 684 ≤ 0)
    (hpath9 : x 644 ≤ 0)
    (hpath10 : x 646 ≤ 0)
    (hpath11 : 1 ≤ x 517)
    (hpath12 : 1 ≤ x 521)
    (hpath13 : x 645 ≤ 0)
    : False := by
  by_cases hsplit : x 518 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node39 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hsplit
  · have hr : 1 ≤ x 518 := by omega
    exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node54 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hr

end ProofLab.Erdos1011N41
