import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Tree25
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Tree26
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R509J229t2_node216 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 644 ≤ 0)
    (hpath1 : x 676 ≤ 0)
    (hpath2 : x 876 ≤ 0)
    (hpath3 : 1 ≤ x 652)
    (hpath4 : x 628 ≤ 0)
    (hpath5 : x 684 ≤ 0)
    (hpath6 : x 740 ≤ 0)
    (hpath7 : x 613 ≤ 0)
    (hpath8 : x 616 ≤ 0)
    (hpath9 : x 614 ≤ 0)
    (hpath10 : x 886 ≤ 0)
    (hpath11 : 1 ≤ x 678)
    (hpath12 : 1 ≤ x 742)
    (hpath13 : 1 ≤ x 621)
    (hpath14 : x 932 ≤ 0)
    (hpath15 : 1 ≤ x 580)
    (hpath16 : 1 ≤ x 564)
    (hpath17 : 1 ≤ x 568)
    (hpath18 : 1 ≤ x 596)
    (hpath19 : 1 ≤ x 600)
    (hpath20 : 1 ≤ x 692)
    (hpath21 : 1 ≤ x 900)
    (hpath22 : 1 ≤ x 748)
    : False := by
  by_cases hsplit : x 996 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l5star_R509J229t2_node214 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hpath21 hpath22 hsplit
  · have hr : 1 ≤ x 996 := by omega
    exact erdos1011_lp_n41_cond_s10a6l5star_R509J229t2_node215 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hpath21 hpath22 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R509J229t2_node217 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 644 ≤ 0)
    (hpath1 : x 676 ≤ 0)
    (hpath2 : x 876 ≤ 0)
    (hpath3 : 1 ≤ x 652)
    (hpath4 : x 628 ≤ 0)
    (hpath5 : x 684 ≤ 0)
    (hpath6 : x 740 ≤ 0)
    (hpath7 : x 613 ≤ 0)
    (hpath8 : x 616 ≤ 0)
    (hpath9 : x 614 ≤ 0)
    (hpath10 : x 886 ≤ 0)
    (hpath11 : 1 ≤ x 678)
    (hpath12 : 1 ≤ x 742)
    (hpath13 : 1 ≤ x 621)
    (hpath14 : x 932 ≤ 0)
    (hpath15 : 1 ≤ x 580)
    (hpath16 : 1 ≤ x 564)
    (hpath17 : 1 ≤ x 568)
    (hpath18 : 1 ≤ x 596)
    (hpath19 : 1 ≤ x 600)
    (hpath20 : 1 ≤ x 692)
    (hpath21 : 1 ≤ x 900)
    : False := by
  by_cases hsplit : x 748 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l5star_R509J229t2_node213 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hpath21 hsplit
  · have hr : 1 ≤ x 748 := by omega
    exact erdos1011_lp_n41_cond_s10a6l5star_R509J229t2_node216 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hpath21 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R509J229t2_node218 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 644 ≤ 0)
    (hpath1 : x 676 ≤ 0)
    (hpath2 : x 876 ≤ 0)
    (hpath3 : 1 ≤ x 652)
    (hpath4 : x 628 ≤ 0)
    (hpath5 : x 684 ≤ 0)
    (hpath6 : x 740 ≤ 0)
    (hpath7 : x 613 ≤ 0)
    (hpath8 : x 616 ≤ 0)
    (hpath9 : x 614 ≤ 0)
    (hpath10 : x 886 ≤ 0)
    (hpath11 : 1 ≤ x 678)
    (hpath12 : 1 ≤ x 742)
    (hpath13 : 1 ≤ x 621)
    (hpath14 : x 932 ≤ 0)
    (hpath15 : 1 ≤ x 580)
    (hpath16 : 1 ≤ x 564)
    (hpath17 : 1 ≤ x 568)
    (hpath18 : 1 ≤ x 596)
    (hpath19 : 1 ≤ x 600)
    (hpath20 : 1 ≤ x 692)
    : False := by
  by_cases hsplit : x 900 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l5star_R509J229t2_node210 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hsplit
  · have hr : 1 ≤ x 900 := by omega
    exact erdos1011_lp_n41_cond_s10a6l5star_R509J229t2_node217 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R509J229t2_node219 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 644 ≤ 0)
    (hpath1 : x 676 ≤ 0)
    (hpath2 : x 876 ≤ 0)
    (hpath3 : 1 ≤ x 652)
    (hpath4 : x 628 ≤ 0)
    (hpath5 : x 684 ≤ 0)
    (hpath6 : x 740 ≤ 0)
    (hpath7 : x 613 ≤ 0)
    (hpath8 : x 616 ≤ 0)
    (hpath9 : x 614 ≤ 0)
    (hpath10 : x 886 ≤ 0)
    (hpath11 : 1 ≤ x 678)
    (hpath12 : 1 ≤ x 742)
    (hpath13 : 1 ≤ x 621)
    (hpath14 : x 932 ≤ 0)
    (hpath15 : 1 ≤ x 580)
    (hpath16 : 1 ≤ x 564)
    (hpath17 : 1 ≤ x 568)
    (hpath18 : 1 ≤ x 596)
    (hpath19 : 1 ≤ x 600)
    : False := by
  by_cases hsplit : x 692 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l5star_R509J229t2_node207 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hsplit
  · have hr : 1 ≤ x 692 := by omega
    exact erdos1011_lp_n41_cond_s10a6l5star_R509J229t2_node218 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R509J229t2_node220 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 644 ≤ 0)
    (hpath1 : x 676 ≤ 0)
    (hpath2 : x 876 ≤ 0)
    (hpath3 : 1 ≤ x 652)
    (hpath4 : x 628 ≤ 0)
    (hpath5 : x 684 ≤ 0)
    (hpath6 : x 740 ≤ 0)
    (hpath7 : x 613 ≤ 0)
    (hpath8 : x 616 ≤ 0)
    (hpath9 : x 614 ≤ 0)
    (hpath10 : x 886 ≤ 0)
    (hpath11 : 1 ≤ x 678)
    (hpath12 : 1 ≤ x 742)
    (hpath13 : 1 ≤ x 621)
    (hpath14 : x 932 ≤ 0)
    (hpath15 : 1 ≤ x 580)
    (hpath16 : 1 ≤ x 564)
    (hpath17 : 1 ≤ x 568)
    (hpath18 : 1 ≤ x 596)
    : False := by
  by_cases hsplit : x 600 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l5star_R509J229t2_node206 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hsplit
  · have hr : 1 ≤ x 600 := by omega
    exact erdos1011_lp_n41_cond_s10a6l5star_R509J229t2_node219 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R509J229t2_node221 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 644 ≤ 0)
    (hpath1 : x 676 ≤ 0)
    (hpath2 : x 876 ≤ 0)
    (hpath3 : 1 ≤ x 652)
    (hpath4 : x 628 ≤ 0)
    (hpath5 : x 684 ≤ 0)
    (hpath6 : x 740 ≤ 0)
    (hpath7 : x 613 ≤ 0)
    (hpath8 : x 616 ≤ 0)
    (hpath9 : x 614 ≤ 0)
    (hpath10 : x 886 ≤ 0)
    (hpath11 : 1 ≤ x 678)
    (hpath12 : 1 ≤ x 742)
    (hpath13 : 1 ≤ x 621)
    (hpath14 : x 932 ≤ 0)
    (hpath15 : 1 ≤ x 580)
    (hpath16 : 1 ≤ x 564)
    (hpath17 : 1 ≤ x 568)
    : False := by
  by_cases hsplit : x 596 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l5star_R509J229t2_node205 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hsplit
  · have hr : 1 ≤ x 596 := by omega
    exact erdos1011_lp_n41_cond_s10a6l5star_R509J229t2_node220 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R509J229t2_node222 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 644 ≤ 0)
    (hpath1 : x 676 ≤ 0)
    (hpath2 : x 876 ≤ 0)
    (hpath3 : 1 ≤ x 652)
    (hpath4 : x 628 ≤ 0)
    (hpath5 : x 684 ≤ 0)
    (hpath6 : x 740 ≤ 0)
    (hpath7 : x 613 ≤ 0)
    (hpath8 : x 616 ≤ 0)
    (hpath9 : x 614 ≤ 0)
    (hpath10 : x 886 ≤ 0)
    (hpath11 : 1 ≤ x 678)
    (hpath12 : 1 ≤ x 742)
    (hpath13 : 1 ≤ x 621)
    (hpath14 : x 932 ≤ 0)
    (hpath15 : 1 ≤ x 580)
    (hpath16 : 1 ≤ x 564)
    : False := by
  by_cases hsplit : x 568 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l5star_R509J229t2_node204 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hsplit
  · have hr : 1 ≤ x 568 := by omega
    exact erdos1011_lp_n41_cond_s10a6l5star_R509J229t2_node221 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R509J229t2_node223 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 644 ≤ 0)
    (hpath1 : x 676 ≤ 0)
    (hpath2 : x 876 ≤ 0)
    (hpath3 : 1 ≤ x 652)
    (hpath4 : x 628 ≤ 0)
    (hpath5 : x 684 ≤ 0)
    (hpath6 : x 740 ≤ 0)
    (hpath7 : x 613 ≤ 0)
    (hpath8 : x 616 ≤ 0)
    (hpath9 : x 614 ≤ 0)
    (hpath10 : x 886 ≤ 0)
    (hpath11 : 1 ≤ x 678)
    (hpath12 : 1 ≤ x 742)
    (hpath13 : 1 ≤ x 621)
    (hpath14 : x 932 ≤ 0)
    (hpath15 : 1 ≤ x 580)
    : False := by
  by_cases hsplit : x 564 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l5star_R509J229t2_node203 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hsplit
  · have hr : 1 ≤ x 564 := by omega
    exact erdos1011_lp_n41_cond_s10a6l5star_R509J229t2_node222 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hr

end ProofLab.Erdos1011N41
