import ProofLab.Erdos1011N41S8L5R63J37T4Leaves0
import ProofLab.Erdos1011N41S8L5R63J37T4Tree4
import ProofLab.Erdos1011N41S8L5R63J37T4Tree5
import ProofLab.Erdos1011N41S8L5R63J37T4Tree6
import ProofLab.Erdos1011N41S8L5R63J37T4Tree7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t4_node64 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 292 ≤ 0)
    (hpath1 : 1 ≤ x 293)
    (hpath2 : 1 ≤ x 229)
    (hpath3 : 1 ≤ x 200)
    (hpath4 : 1 ≤ x 201)
    (hpath5 : x 232 ≤ 0)
    : False := by
  by_cases hsplit : x 204 ≤ 0
  · exact erdos1011_lp_n41_s8l5_R63J37t4_node56 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 204 := by omega
    exact erdos1011_lp_n41_s8l5_R63J37t4_node63 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t4_node65 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 292 ≤ 0)
    (hpath1 : 1 ≤ x 293)
    (hpath2 : 1 ≤ x 229)
    (hpath3 : 1 ≤ x 200)
    (hpath4 : 1 ≤ x 201)
    (hpath5 : 1 ≤ x 232)
    : False := by
  apply erdos1011_lp_n41_s8l5_R63J37t4_leaf1 x ?_ hbounds ?_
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

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t4_node66 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 292 ≤ 0)
    (hpath1 : 1 ≤ x 293)
    (hpath2 : 1 ≤ x 229)
    (hpath3 : 1 ≤ x 200)
    (hpath4 : 1 ≤ x 201)
    : False := by
  by_cases hsplit : x 232 ≤ 0
  · exact erdos1011_lp_n41_s8l5_R63J37t4_node64 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 232 := by omega
    exact erdos1011_lp_n41_s8l5_R63J37t4_node65 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t4_node67 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 292 ≤ 0)
    (hpath1 : 1 ≤ x 293)
    (hpath2 : 1 ≤ x 229)
    (hpath3 : 1 ≤ x 200)
    : False := by
  by_cases hsplit : x 201 ≤ 0
  · exact erdos1011_lp_n41_s8l5_R63J37t4_node55 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 201 := by omega
    exact erdos1011_lp_n41_s8l5_R63J37t4_node66 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t4_node68 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 292 ≤ 0)
    (hpath1 : 1 ≤ x 293)
    (hpath2 : 1 ≤ x 229)
    : False := by
  by_cases hsplit : x 200 ≤ 0
  · exact erdos1011_lp_n41_s8l5_R63J37t4_node54 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 200 := by omega
    exact erdos1011_lp_n41_s8l5_R63J37t4_node67 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t4_node69 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 292 ≤ 0)
    (hpath1 : 1 ≤ x 293)
    : False := by
  by_cases hsplit : x 229 ≤ 0
  · exact erdos1011_lp_n41_s8l5_R63J37t4_node45 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 229 := by omega
    exact erdos1011_lp_n41_s8l5_R63J37t4_node68 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t4_node70 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 292 ≤ 0)
    : False := by
  by_cases hsplit : x 293 ≤ 0
  · exact erdos1011_lp_n41_s8l5_R63J37t4_node34 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 293 := by omega
    exact erdos1011_lp_n41_s8l5_R63J37t4_node69 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t4_node71 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 292)
    : False := by
  apply erdos1011_lp_n41_s8l5_R63J37t4_leaf0 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0
    · exact hrows r hbase
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0
    · exact hidx r hbase p hp
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide


end ProofLab.Erdos1011N41
