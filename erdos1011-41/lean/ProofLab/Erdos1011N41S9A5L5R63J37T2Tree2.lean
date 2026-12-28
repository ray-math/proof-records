import ProofLab.Erdos1011N41S9A5L5R63J37T2Leaves19
import ProofLab.Erdos1011N41S9A5L5R63J37T2Leaves20
import ProofLab.Erdos1011N41S9A5L5R63J37T2Tree1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t2_node16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 357 ≤ 0)
    (hpath1 : x 358 ≤ 0)
    (hpath2 : x 372 ≤ 0)
    (hpath3 : x 420 ≤ 0)
    (hpath4 : x 421 ≤ 0)
    (hpath5 : x 422 ≤ 0)
    (hpath6 : 1 ≤ x 360)
    (hpath7 : x 428 ≤ 0)
    (hpath8 : 1 ≤ x 549)
    (hpath9 : 1 ≤ x 558)
    (hpath10 : 1 ≤ x 436)
    : False := by
  apply erdos1011_lp_n41_s9a5l5_R63J37t2_leaf41 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10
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
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10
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
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t2_node17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 357 ≤ 0)
    (hpath1 : x 358 ≤ 0)
    (hpath2 : x 372 ≤ 0)
    (hpath3 : x 420 ≤ 0)
    (hpath4 : x 421 ≤ 0)
    (hpath5 : x 422 ≤ 0)
    (hpath6 : 1 ≤ x 360)
    (hpath7 : x 428 ≤ 0)
    (hpath8 : 1 ≤ x 549)
    (hpath9 : 1 ≤ x 558)
    : False := by
  by_cases hsplit : x 436 ≤ 0
  · exact erdos1011_lp_n41_s9a5l5_R63J37t2_node15 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hsplit
  · have hr : 1 ≤ x 436 := by omega
    exact erdos1011_lp_n41_s9a5l5_R63J37t2_node16 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t2_node18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 357 ≤ 0)
    (hpath1 : x 358 ≤ 0)
    (hpath2 : x 372 ≤ 0)
    (hpath3 : x 420 ≤ 0)
    (hpath4 : x 421 ≤ 0)
    (hpath5 : x 422 ≤ 0)
    (hpath6 : 1 ≤ x 360)
    (hpath7 : x 428 ≤ 0)
    (hpath8 : 1 ≤ x 549)
    : False := by
  by_cases hsplit : x 558 ≤ 0
  · exact erdos1011_lp_n41_s9a5l5_R63J37t2_node12 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hsplit
  · have hr : 1 ≤ x 558 := by omega
    exact erdos1011_lp_n41_s9a5l5_R63J37t2_node17 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t2_node19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 357 ≤ 0)
    (hpath1 : x 358 ≤ 0)
    (hpath2 : x 372 ≤ 0)
    (hpath3 : x 420 ≤ 0)
    (hpath4 : x 421 ≤ 0)
    (hpath5 : x 422 ≤ 0)
    (hpath6 : 1 ≤ x 360)
    (hpath7 : x 428 ≤ 0)
    : False := by
  by_cases hsplit : x 549 ≤ 0
  · exact erdos1011_lp_n41_s9a5l5_R63J37t2_node11 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hsplit
  · have hr : 1 ≤ x 549 := by omega
    exact erdos1011_lp_n41_s9a5l5_R63J37t2_node18 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t2_node20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 357 ≤ 0)
    (hpath1 : x 358 ≤ 0)
    (hpath2 : x 372 ≤ 0)
    (hpath3 : x 420 ≤ 0)
    (hpath4 : x 421 ≤ 0)
    (hpath5 : x 422 ≤ 0)
    (hpath6 : 1 ≤ x 360)
    (hpath7 : 1 ≤ x 428)
    : False := by
  apply erdos1011_lp_n41_s9a5l5_R63J37t2_leaf40 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7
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
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7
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

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t2_node21 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 357 ≤ 0)
    (hpath1 : x 358 ≤ 0)
    (hpath2 : x 372 ≤ 0)
    (hpath3 : x 420 ≤ 0)
    (hpath4 : x 421 ≤ 0)
    (hpath5 : x 422 ≤ 0)
    (hpath6 : 1 ≤ x 360)
    : False := by
  by_cases hsplit : x 428 ≤ 0
  · exact erdos1011_lp_n41_s9a5l5_R63J37t2_node19 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hsplit
  · have hr : 1 ≤ x 428 := by omega
    exact erdos1011_lp_n41_s9a5l5_R63J37t2_node20 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t2_node22 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 357 ≤ 0)
    (hpath1 : x 358 ≤ 0)
    (hpath2 : x 372 ≤ 0)
    (hpath3 : x 420 ≤ 0)
    (hpath4 : x 421 ≤ 0)
    (hpath5 : x 422 ≤ 0)
    : False := by
  by_cases hsplit : x 360 ≤ 0
  · exact erdos1011_lp_n41_s9a5l5_R63J37t2_node10 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 360 := by omega
    exact erdos1011_lp_n41_s9a5l5_R63J37t2_node21 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t2_node23 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 357 ≤ 0)
    (hpath1 : x 358 ≤ 0)
    (hpath2 : x 372 ≤ 0)
    (hpath3 : x 420 ≤ 0)
    (hpath4 : x 421 ≤ 0)
    (hpath5 : 1 ≤ x 422)
    : False := by
  apply erdos1011_lp_n41_s9a5l5_R63J37t2_leaf39 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5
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
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5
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


end ProofLab.Erdos1011N41
