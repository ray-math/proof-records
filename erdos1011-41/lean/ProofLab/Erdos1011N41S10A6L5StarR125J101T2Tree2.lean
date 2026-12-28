import ProofLab.Erdos1011N41S10A6L5StarR125J101T2Leaves2
import ProofLab.Erdos1011N41S10A6L5StarR125J101T2Leaves3
import ProofLab.Erdos1011N41S10A6L5StarR125J101T2Tree0
import ProofLab.Erdos1011N41S10A6L5StarR125J101T2Tree1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R125J101t2_node16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 676 ≤ 0)
    (hpath1 : x 677 ≤ 0)
    (hpath2 : 1 ≤ x 905)
    (hpath3 : 1 ≤ x 680)
    : False := by
  apply erdos1011_lp_n41_s10a6l5star_R125J101t2_leaf7 x ?_ hbounds ?_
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
theorem erdos1011_lp_n41_s10a6l5star_R125J101t2_node17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 676 ≤ 0)
    (hpath1 : x 677 ≤ 0)
    (hpath2 : 1 ≤ x 905)
    : False := by
  by_cases hsplit : x 680 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R125J101t2_node15 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 680 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R125J101t2_node16 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R125J101t2_node18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 676 ≤ 0)
    (hpath1 : x 677 ≤ 0)
    : False := by
  by_cases hsplit : x 905 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R125J101t2_node0 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 905 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R125J101t2_node17 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R125J101t2_node19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 676 ≤ 0)
    (hpath1 : 1 ≤ x 677)
    (hpath2 : x 870 ≤ 0)
    (hpath3 : x 876 ≤ 0)
    (hpath4 : x 742 ≤ 0)
    (hpath5 : x 678 ≤ 0)
    : False := by
  apply erdos1011_lp_n41_s10a6l5star_R125J101t2_leaf6 x ?_ hbounds ?_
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
theorem erdos1011_lp_n41_s10a6l5star_R125J101t2_node20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 676 ≤ 0)
    (hpath1 : 1 ≤ x 677)
    (hpath2 : x 870 ≤ 0)
    (hpath3 : x 876 ≤ 0)
    (hpath4 : x 742 ≤ 0)
    (hpath5 : 1 ≤ x 678)
    : False := by
  apply erdos1011_lp_n41_s10a6l5star_R125J101t2_leaf5 x ?_ hbounds ?_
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
theorem erdos1011_lp_n41_s10a6l5star_R125J101t2_node21 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 676 ≤ 0)
    (hpath1 : 1 ≤ x 677)
    (hpath2 : x 870 ≤ 0)
    (hpath3 : x 876 ≤ 0)
    (hpath4 : x 742 ≤ 0)
    : False := by
  by_cases hsplit : x 678 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R125J101t2_node19 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 678 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R125J101t2_node20 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R125J101t2_node22 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 676 ≤ 0)
    (hpath1 : 1 ≤ x 677)
    (hpath2 : x 870 ≤ 0)
    (hpath3 : x 876 ≤ 0)
    (hpath4 : 1 ≤ x 742)
    : False := by
  apply erdos1011_lp_n41_s10a6l5star_R125J101t2_leaf4 x ?_ hbounds ?_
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
theorem erdos1011_lp_n41_s10a6l5star_R125J101t2_node23 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 676 ≤ 0)
    (hpath1 : 1 ≤ x 677)
    (hpath2 : x 870 ≤ 0)
    (hpath3 : x 876 ≤ 0)
    : False := by
  by_cases hsplit : x 742 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R125J101t2_node21 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 742 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R125J101t2_node22 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr


end ProofLab.Erdos1011N41
