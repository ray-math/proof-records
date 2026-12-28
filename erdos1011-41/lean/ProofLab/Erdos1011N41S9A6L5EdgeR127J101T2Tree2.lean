import ProofLab.Erdos1011N41S9A6L5EdgeR127J101T2Leaves12
import ProofLab.Erdos1011N41S9A6L5EdgeR127J101T2Leaves13
import ProofLab.Erdos1011N41S9A6L5EdgeR127J101T2Leaves14
import ProofLab.Erdos1011N41S9A6L5EdgeR127J101T2Tree0
import ProofLab.Erdos1011N41S9A6L5EdgeR127J101T2Tree1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t2_node16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 366 ≤ 0)
    (hpath1 : x 357 ≤ 0)
    (hpath2 : x 374 ≤ 0)
    (hpath3 : x 524 ≤ 0)
    (hpath4 : x 360 ≤ 0)
    : False := by
  by_cases hsplit : x 564 ≤ 0
  · exact erdos1011_lp_n41_s9a6l5edge_R127J101t2_node6 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 564 := by omega
    exact erdos1011_lp_n41_s9a6l5edge_R127J101t2_node15 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t2_node17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 366 ≤ 0)
    (hpath1 : x 357 ≤ 0)
    (hpath2 : x 374 ≤ 0)
    (hpath3 : x 524 ≤ 0)
    (hpath4 : 1 ≤ x 360)
    : False := by
  apply erdos1011_lp_n41_s9a6l5edge_R127J101t2_leaf28 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4
    · exact hrows r hbase
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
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
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4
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
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t2_node18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 366 ≤ 0)
    (hpath1 : x 357 ≤ 0)
    (hpath2 : x 374 ≤ 0)
    (hpath3 : x 524 ≤ 0)
    : False := by
  by_cases hsplit : x 360 ≤ 0
  · exact erdos1011_lp_n41_s9a6l5edge_R127J101t2_node16 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 360 := by omega
    exact erdos1011_lp_n41_s9a6l5edge_R127J101t2_node17 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t2_node19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 366 ≤ 0)
    (hpath1 : x 357 ≤ 0)
    (hpath2 : x 374 ≤ 0)
    (hpath3 : 1 ≤ x 524)
    (hpath4 : x 532 ≤ 0)
    (hpath5 : x 360 ≤ 0)
    (hpath6 : x 556 ≤ 0)
    (hpath7 : x 485 ≤ 0)
    (hpath8 : x 488 ≤ 0)
    (hpath9 : x 390 ≤ 0)
    : False := by
  apply erdos1011_lp_n41_s9a6l5edge_R127J101t2_leaf27 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9
    · exact hrows r hbase
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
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
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9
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
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t2_node20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 366 ≤ 0)
    (hpath1 : x 357 ≤ 0)
    (hpath2 : x 374 ≤ 0)
    (hpath3 : 1 ≤ x 524)
    (hpath4 : x 532 ≤ 0)
    (hpath5 : x 360 ≤ 0)
    (hpath6 : x 556 ≤ 0)
    (hpath7 : x 485 ≤ 0)
    (hpath8 : x 488 ≤ 0)
    (hpath9 : 1 ≤ x 390)
    : False := by
  apply erdos1011_lp_n41_s9a6l5edge_R127J101t2_leaf26 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9
    · exact hrows r hbase
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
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
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9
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
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t2_node21 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 366 ≤ 0)
    (hpath1 : x 357 ≤ 0)
    (hpath2 : x 374 ≤ 0)
    (hpath3 : 1 ≤ x 524)
    (hpath4 : x 532 ≤ 0)
    (hpath5 : x 360 ≤ 0)
    (hpath6 : x 556 ≤ 0)
    (hpath7 : x 485 ≤ 0)
    (hpath8 : x 488 ≤ 0)
    : False := by
  by_cases hsplit : x 390 ≤ 0
  · exact erdos1011_lp_n41_s9a6l5edge_R127J101t2_node19 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hsplit
  · have hr : 1 ≤ x 390 := by omega
    exact erdos1011_lp_n41_s9a6l5edge_R127J101t2_node20 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t2_node22 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 366 ≤ 0)
    (hpath1 : x 357 ≤ 0)
    (hpath2 : x 374 ≤ 0)
    (hpath3 : 1 ≤ x 524)
    (hpath4 : x 532 ≤ 0)
    (hpath5 : x 360 ≤ 0)
    (hpath6 : x 556 ≤ 0)
    (hpath7 : x 485 ≤ 0)
    (hpath8 : 1 ≤ x 488)
    : False := by
  apply erdos1011_lp_n41_s9a6l5edge_R127J101t2_leaf25 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8
    · exact hrows r hbase
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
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
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8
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
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t2_node23 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 366 ≤ 0)
    (hpath1 : x 357 ≤ 0)
    (hpath2 : x 374 ≤ 0)
    (hpath3 : 1 ≤ x 524)
    (hpath4 : x 532 ≤ 0)
    (hpath5 : x 360 ≤ 0)
    (hpath6 : x 556 ≤ 0)
    (hpath7 : x 485 ≤ 0)
    : False := by
  by_cases hsplit : x 488 ≤ 0
  · exact erdos1011_lp_n41_s9a6l5edge_R127J101t2_node21 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hsplit
  · have hr : 1 ≤ x 488 := by omega
    exact erdos1011_lp_n41_s9a6l5edge_R127J101t2_node22 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hr


end ProofLab.Erdos1011N41
