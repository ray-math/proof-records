import ProofLab.Erdos1011N41S9A4L5R127J101T2Leaves2
import ProofLab.Erdos1011N41S9A4L5R127J101T2Tree5
import ProofLab.Erdos1011N41S9A4L5R127J101T2Tree6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t2_node56 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 357)
    (hpath1 : x 374 ≤ 0)
    (hpath2 : x 500 ≤ 0)
    (hpath3 : x 486 ≤ 0)
    (hpath4 : 1 ≤ x 292)
    (hpath5 : 1 ≤ x 270)
    (hpath6 : 1 ≤ x 276)
    (hpath7 : 1 ≤ x 278)
    (hpath8 : 1 ≤ x 388)
    : False := by
  by_cases hsplit : x 420 ≤ 0
  · exact erdos1011_lp_n41_s9a4l5_R127J101t2_node50 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hsplit
  · have hr : 1 ≤ x 420 := by omega
    exact erdos1011_lp_n41_s9a4l5_R127J101t2_node55 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t2_node57 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 357)
    (hpath1 : x 374 ≤ 0)
    (hpath2 : x 500 ≤ 0)
    (hpath3 : x 486 ≤ 0)
    (hpath4 : 1 ≤ x 292)
    (hpath5 : 1 ≤ x 270)
    (hpath6 : 1 ≤ x 276)
    (hpath7 : 1 ≤ x 278)
    : False := by
  by_cases hsplit : x 388 ≤ 0
  · exact erdos1011_lp_n41_s9a4l5_R127J101t2_node49 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hsplit
  · have hr : 1 ≤ x 388 := by omega
    exact erdos1011_lp_n41_s9a4l5_R127J101t2_node56 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t2_node58 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 357)
    (hpath1 : x 374 ≤ 0)
    (hpath2 : x 500 ≤ 0)
    (hpath3 : x 486 ≤ 0)
    (hpath4 : 1 ≤ x 292)
    (hpath5 : 1 ≤ x 270)
    (hpath6 : 1 ≤ x 276)
    : False := by
  by_cases hsplit : x 278 ≤ 0
  · exact erdos1011_lp_n41_s9a4l5_R127J101t2_node48 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hsplit
  · have hr : 1 ≤ x 278 := by omega
    exact erdos1011_lp_n41_s9a4l5_R127J101t2_node57 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t2_node59 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 357)
    (hpath1 : x 374 ≤ 0)
    (hpath2 : x 500 ≤ 0)
    (hpath3 : x 486 ≤ 0)
    (hpath4 : 1 ≤ x 292)
    (hpath5 : 1 ≤ x 270)
    : False := by
  by_cases hsplit : x 276 ≤ 0
  · exact erdos1011_lp_n41_s9a4l5_R127J101t2_node47 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 276 := by omega
    exact erdos1011_lp_n41_s9a4l5_R127J101t2_node58 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t2_node60 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 357)
    (hpath1 : x 374 ≤ 0)
    (hpath2 : x 500 ≤ 0)
    (hpath3 : x 486 ≤ 0)
    (hpath4 : 1 ≤ x 292)
    : False := by
  by_cases hsplit : x 270 ≤ 0
  · exact erdos1011_lp_n41_s9a4l5_R127J101t2_node46 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 270 := by omega
    exact erdos1011_lp_n41_s9a4l5_R127J101t2_node59 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t2_node61 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 357)
    (hpath1 : x 374 ≤ 0)
    (hpath2 : x 500 ≤ 0)
    (hpath3 : x 486 ≤ 0)
    : False := by
  by_cases hsplit : x 292 ≤ 0
  · exact erdos1011_lp_n41_s9a4l5_R127J101t2_node45 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 292 := by omega
    exact erdos1011_lp_n41_s9a4l5_R127J101t2_node60 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t2_node62 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 357)
    (hpath1 : x 374 ≤ 0)
    (hpath2 : x 500 ≤ 0)
    (hpath3 : 1 ≤ x 486)
    : False := by
  apply erdos1011_lp_n41_s9a4l5_R127J101t2_leaf5 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3
    · exact hrows r hbase
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3
    · exact hidx r hbase p hp
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t2_node63 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 357)
    (hpath1 : x 374 ≤ 0)
    (hpath2 : x 500 ≤ 0)
    : False := by
  by_cases hsplit : x 486 ≤ 0
  · exact erdos1011_lp_n41_s9a4l5_R127J101t2_node61 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 486 := by omega
    exact erdos1011_lp_n41_s9a4l5_R127J101t2_node62 x hrows hbounds hidx hpath0 hpath1 hpath2 hr


end ProofLab.Erdos1011N41
