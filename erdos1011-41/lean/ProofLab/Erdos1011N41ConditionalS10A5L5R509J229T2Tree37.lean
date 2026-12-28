import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Leaves6
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Leaves7
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Leaves8
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Tree36
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node296 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 516)
    (hpath1 : 1 ≤ x 517)
    (hpath2 : 1 ≤ x 518)
    (hpath3 : 1 ≤ x 520)
    (hpath4 : 1 ≤ x 521)
    (hpath5 : 1 ≤ x 646)
    (hpath6 : 1 ≤ x 524)
    (hpath7 : 1 ≤ x 525)
    (hpath8 : 1 ≤ x 526)
    (hpath9 : 1 ≤ x 532)
    (hpath10 : 1 ≤ x 534)
    (hpath11 : 1 ≤ x 536)
    (hpath12 : 1 ≤ x 548)
    (hpath13 : 1 ≤ x 549)
    (hpath14 : 1 ≤ x 550)
    (hpath15 : 1 ≤ x 552)
    (hpath16 : 1 ≤ x 553)
    (hpath17 : 1 ≤ x 556)
    (hpath18 : 1 ≤ x 557)
    (hpath19 : 1 ≤ x 558)
    (hpath20 : 1 ≤ x 564)
    (hpath21 : 1 ≤ x 566)
    (hpath22 : 1 ≤ x 568)
    (hpath23 : 1 ≤ x 580)
    (hpath24 : 1 ≤ x 581)
    (hpath25 : 1 ≤ x 582)
    (hpath26 : 1 ≤ x 588)
    (hpath27 : 1 ≤ x 584)
    (hpath28 : 1 ≤ x 596)
    (hpath29 : 1 ≤ x 613)
    (hpath30 : 1 ≤ x 616)
    (hpath31 : 1 ≤ x 644)
    (hpath32 : 1 ≤ x 676)
    (hpath33 : 1 ≤ x 740)
    (hpath34 : 1 ≤ x 3)
    (hpath35 : 1 ≤ x 8)
    (hpath36 : 1 ≤ x 15)
    (hpath37 : 1 ≤ x 17)
    (hpath38 : 1 ≤ x 28)
    (hpath39 : x 16 ≤ 0)
    (hpath40 : 1 ≤ x 35)
    (hpath41 : x 36 ≤ 0)
    (hpath42 : x 884 ≤ 0)
    : False := by
  apply erdos1011_lp_n41_cond_s10a5l5_R509J229t2_leaf16 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12 | hbr13 | hbr14 | hbr15 | hbr16 | hbr17 | hbr18 | hbr19 | hbr20 | hbr21 | hbr22 | hbr23 | hbr24 | hbr25 | hbr26 | hbr27 | hbr28 | hbr29 | hbr30 | hbr31 | hbr32 | hbr33 | hbr34 | hbr35 | hbr36 | hbr37 | hbr38 | hbr39 | hbr40 | hbr41 | hbr42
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
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12 | hbr13 | hbr14 | hbr15 | hbr16 | hbr17 | hbr18 | hbr19 | hbr20 | hbr21 | hbr22 | hbr23 | hbr24 | hbr25 | hbr26 | hbr27 | hbr28 | hbr29 | hbr30 | hbr31 | hbr32 | hbr33 | hbr34 | hbr35 | hbr36 | hbr37 | hbr38 | hbr39 | hbr40 | hbr41 | hbr42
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
theorem erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node297 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 516)
    (hpath1 : 1 ≤ x 517)
    (hpath2 : 1 ≤ x 518)
    (hpath3 : 1 ≤ x 520)
    (hpath4 : 1 ≤ x 521)
    (hpath5 : 1 ≤ x 646)
    (hpath6 : 1 ≤ x 524)
    (hpath7 : 1 ≤ x 525)
    (hpath8 : 1 ≤ x 526)
    (hpath9 : 1 ≤ x 532)
    (hpath10 : 1 ≤ x 534)
    (hpath11 : 1 ≤ x 536)
    (hpath12 : 1 ≤ x 548)
    (hpath13 : 1 ≤ x 549)
    (hpath14 : 1 ≤ x 550)
    (hpath15 : 1 ≤ x 552)
    (hpath16 : 1 ≤ x 553)
    (hpath17 : 1 ≤ x 556)
    (hpath18 : 1 ≤ x 557)
    (hpath19 : 1 ≤ x 558)
    (hpath20 : 1 ≤ x 564)
    (hpath21 : 1 ≤ x 566)
    (hpath22 : 1 ≤ x 568)
    (hpath23 : 1 ≤ x 580)
    (hpath24 : 1 ≤ x 581)
    (hpath25 : 1 ≤ x 582)
    (hpath26 : 1 ≤ x 588)
    (hpath27 : 1 ≤ x 584)
    (hpath28 : 1 ≤ x 596)
    (hpath29 : 1 ≤ x 613)
    (hpath30 : 1 ≤ x 616)
    (hpath31 : 1 ≤ x 644)
    (hpath32 : 1 ≤ x 676)
    (hpath33 : 1 ≤ x 740)
    (hpath34 : 1 ≤ x 3)
    (hpath35 : 1 ≤ x 8)
    (hpath36 : 1 ≤ x 15)
    (hpath37 : 1 ≤ x 17)
    (hpath38 : 1 ≤ x 28)
    (hpath39 : x 16 ≤ 0)
    (hpath40 : 1 ≤ x 35)
    (hpath41 : x 36 ≤ 0)
    (hpath42 : 1 ≤ x 884)
    : False := by
  apply erdos1011_lp_n41_cond_s10a5l5_R509J229t2_leaf15 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12 | hbr13 | hbr14 | hbr15 | hbr16 | hbr17 | hbr18 | hbr19 | hbr20 | hbr21 | hbr22 | hbr23 | hbr24 | hbr25 | hbr26 | hbr27 | hbr28 | hbr29 | hbr30 | hbr31 | hbr32 | hbr33 | hbr34 | hbr35 | hbr36 | hbr37 | hbr38 | hbr39 | hbr40 | hbr41 | hbr42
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
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12 | hbr13 | hbr14 | hbr15 | hbr16 | hbr17 | hbr18 | hbr19 | hbr20 | hbr21 | hbr22 | hbr23 | hbr24 | hbr25 | hbr26 | hbr27 | hbr28 | hbr29 | hbr30 | hbr31 | hbr32 | hbr33 | hbr34 | hbr35 | hbr36 | hbr37 | hbr38 | hbr39 | hbr40 | hbr41 | hbr42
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
theorem erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node298 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 516)
    (hpath1 : 1 ≤ x 517)
    (hpath2 : 1 ≤ x 518)
    (hpath3 : 1 ≤ x 520)
    (hpath4 : 1 ≤ x 521)
    (hpath5 : 1 ≤ x 646)
    (hpath6 : 1 ≤ x 524)
    (hpath7 : 1 ≤ x 525)
    (hpath8 : 1 ≤ x 526)
    (hpath9 : 1 ≤ x 532)
    (hpath10 : 1 ≤ x 534)
    (hpath11 : 1 ≤ x 536)
    (hpath12 : 1 ≤ x 548)
    (hpath13 : 1 ≤ x 549)
    (hpath14 : 1 ≤ x 550)
    (hpath15 : 1 ≤ x 552)
    (hpath16 : 1 ≤ x 553)
    (hpath17 : 1 ≤ x 556)
    (hpath18 : 1 ≤ x 557)
    (hpath19 : 1 ≤ x 558)
    (hpath20 : 1 ≤ x 564)
    (hpath21 : 1 ≤ x 566)
    (hpath22 : 1 ≤ x 568)
    (hpath23 : 1 ≤ x 580)
    (hpath24 : 1 ≤ x 581)
    (hpath25 : 1 ≤ x 582)
    (hpath26 : 1 ≤ x 588)
    (hpath27 : 1 ≤ x 584)
    (hpath28 : 1 ≤ x 596)
    (hpath29 : 1 ≤ x 613)
    (hpath30 : 1 ≤ x 616)
    (hpath31 : 1 ≤ x 644)
    (hpath32 : 1 ≤ x 676)
    (hpath33 : 1 ≤ x 740)
    (hpath34 : 1 ≤ x 3)
    (hpath35 : 1 ≤ x 8)
    (hpath36 : 1 ≤ x 15)
    (hpath37 : 1 ≤ x 17)
    (hpath38 : 1 ≤ x 28)
    (hpath39 : x 16 ≤ 0)
    (hpath40 : 1 ≤ x 35)
    (hpath41 : x 36 ≤ 0)
    : False := by
  by_cases hsplit : x 884 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node296 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hpath21 hpath22 hpath23 hpath24 hpath25 hpath26 hpath27 hpath28 hpath29 hpath30 hpath31 hpath32 hpath33 hpath34 hpath35 hpath36 hpath37 hpath38 hpath39 hpath40 hpath41 hsplit
  · have hr : 1 ≤ x 884 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node297 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hpath21 hpath22 hpath23 hpath24 hpath25 hpath26 hpath27 hpath28 hpath29 hpath30 hpath31 hpath32 hpath33 hpath34 hpath35 hpath36 hpath37 hpath38 hpath39 hpath40 hpath41 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node299 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 516)
    (hpath1 : 1 ≤ x 517)
    (hpath2 : 1 ≤ x 518)
    (hpath3 : 1 ≤ x 520)
    (hpath4 : 1 ≤ x 521)
    (hpath5 : 1 ≤ x 646)
    (hpath6 : 1 ≤ x 524)
    (hpath7 : 1 ≤ x 525)
    (hpath8 : 1 ≤ x 526)
    (hpath9 : 1 ≤ x 532)
    (hpath10 : 1 ≤ x 534)
    (hpath11 : 1 ≤ x 536)
    (hpath12 : 1 ≤ x 548)
    (hpath13 : 1 ≤ x 549)
    (hpath14 : 1 ≤ x 550)
    (hpath15 : 1 ≤ x 552)
    (hpath16 : 1 ≤ x 553)
    (hpath17 : 1 ≤ x 556)
    (hpath18 : 1 ≤ x 557)
    (hpath19 : 1 ≤ x 558)
    (hpath20 : 1 ≤ x 564)
    (hpath21 : 1 ≤ x 566)
    (hpath22 : 1 ≤ x 568)
    (hpath23 : 1 ≤ x 580)
    (hpath24 : 1 ≤ x 581)
    (hpath25 : 1 ≤ x 582)
    (hpath26 : 1 ≤ x 588)
    (hpath27 : 1 ≤ x 584)
    (hpath28 : 1 ≤ x 596)
    (hpath29 : 1 ≤ x 613)
    (hpath30 : 1 ≤ x 616)
    (hpath31 : 1 ≤ x 644)
    (hpath32 : 1 ≤ x 676)
    (hpath33 : 1 ≤ x 740)
    (hpath34 : 1 ≤ x 3)
    (hpath35 : 1 ≤ x 8)
    (hpath36 : 1 ≤ x 15)
    (hpath37 : 1 ≤ x 17)
    (hpath38 : 1 ≤ x 28)
    (hpath39 : x 16 ≤ 0)
    (hpath40 : 1 ≤ x 35)
    (hpath41 : 1 ≤ x 36)
    : False := by
  apply erdos1011_lp_n41_cond_s10a5l5_R509J229t2_leaf14 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12 | hbr13 | hbr14 | hbr15 | hbr16 | hbr17 | hbr18 | hbr19 | hbr20 | hbr21 | hbr22 | hbr23 | hbr24 | hbr25 | hbr26 | hbr27 | hbr28 | hbr29 | hbr30 | hbr31 | hbr32 | hbr33 | hbr34 | hbr35 | hbr36 | hbr37 | hbr38 | hbr39 | hbr40 | hbr41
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
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12 | hbr13 | hbr14 | hbr15 | hbr16 | hbr17 | hbr18 | hbr19 | hbr20 | hbr21 | hbr22 | hbr23 | hbr24 | hbr25 | hbr26 | hbr27 | hbr28 | hbr29 | hbr30 | hbr31 | hbr32 | hbr33 | hbr34 | hbr35 | hbr36 | hbr37 | hbr38 | hbr39 | hbr40 | hbr41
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
theorem erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node300 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 516)
    (hpath1 : 1 ≤ x 517)
    (hpath2 : 1 ≤ x 518)
    (hpath3 : 1 ≤ x 520)
    (hpath4 : 1 ≤ x 521)
    (hpath5 : 1 ≤ x 646)
    (hpath6 : 1 ≤ x 524)
    (hpath7 : 1 ≤ x 525)
    (hpath8 : 1 ≤ x 526)
    (hpath9 : 1 ≤ x 532)
    (hpath10 : 1 ≤ x 534)
    (hpath11 : 1 ≤ x 536)
    (hpath12 : 1 ≤ x 548)
    (hpath13 : 1 ≤ x 549)
    (hpath14 : 1 ≤ x 550)
    (hpath15 : 1 ≤ x 552)
    (hpath16 : 1 ≤ x 553)
    (hpath17 : 1 ≤ x 556)
    (hpath18 : 1 ≤ x 557)
    (hpath19 : 1 ≤ x 558)
    (hpath20 : 1 ≤ x 564)
    (hpath21 : 1 ≤ x 566)
    (hpath22 : 1 ≤ x 568)
    (hpath23 : 1 ≤ x 580)
    (hpath24 : 1 ≤ x 581)
    (hpath25 : 1 ≤ x 582)
    (hpath26 : 1 ≤ x 588)
    (hpath27 : 1 ≤ x 584)
    (hpath28 : 1 ≤ x 596)
    (hpath29 : 1 ≤ x 613)
    (hpath30 : 1 ≤ x 616)
    (hpath31 : 1 ≤ x 644)
    (hpath32 : 1 ≤ x 676)
    (hpath33 : 1 ≤ x 740)
    (hpath34 : 1 ≤ x 3)
    (hpath35 : 1 ≤ x 8)
    (hpath36 : 1 ≤ x 15)
    (hpath37 : 1 ≤ x 17)
    (hpath38 : 1 ≤ x 28)
    (hpath39 : x 16 ≤ 0)
    (hpath40 : 1 ≤ x 35)
    : False := by
  by_cases hsplit : x 36 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node298 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hpath21 hpath22 hpath23 hpath24 hpath25 hpath26 hpath27 hpath28 hpath29 hpath30 hpath31 hpath32 hpath33 hpath34 hpath35 hpath36 hpath37 hpath38 hpath39 hpath40 hsplit
  · have hr : 1 ≤ x 36 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node299 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hpath21 hpath22 hpath23 hpath24 hpath25 hpath26 hpath27 hpath28 hpath29 hpath30 hpath31 hpath32 hpath33 hpath34 hpath35 hpath36 hpath37 hpath38 hpath39 hpath40 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node301 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 516)
    (hpath1 : 1 ≤ x 517)
    (hpath2 : 1 ≤ x 518)
    (hpath3 : 1 ≤ x 520)
    (hpath4 : 1 ≤ x 521)
    (hpath5 : 1 ≤ x 646)
    (hpath6 : 1 ≤ x 524)
    (hpath7 : 1 ≤ x 525)
    (hpath8 : 1 ≤ x 526)
    (hpath9 : 1 ≤ x 532)
    (hpath10 : 1 ≤ x 534)
    (hpath11 : 1 ≤ x 536)
    (hpath12 : 1 ≤ x 548)
    (hpath13 : 1 ≤ x 549)
    (hpath14 : 1 ≤ x 550)
    (hpath15 : 1 ≤ x 552)
    (hpath16 : 1 ≤ x 553)
    (hpath17 : 1 ≤ x 556)
    (hpath18 : 1 ≤ x 557)
    (hpath19 : 1 ≤ x 558)
    (hpath20 : 1 ≤ x 564)
    (hpath21 : 1 ≤ x 566)
    (hpath22 : 1 ≤ x 568)
    (hpath23 : 1 ≤ x 580)
    (hpath24 : 1 ≤ x 581)
    (hpath25 : 1 ≤ x 582)
    (hpath26 : 1 ≤ x 588)
    (hpath27 : 1 ≤ x 584)
    (hpath28 : 1 ≤ x 596)
    (hpath29 : 1 ≤ x 613)
    (hpath30 : 1 ≤ x 616)
    (hpath31 : 1 ≤ x 644)
    (hpath32 : 1 ≤ x 676)
    (hpath33 : 1 ≤ x 740)
    (hpath34 : 1 ≤ x 3)
    (hpath35 : 1 ≤ x 8)
    (hpath36 : 1 ≤ x 15)
    (hpath37 : 1 ≤ x 17)
    (hpath38 : 1 ≤ x 28)
    (hpath39 : x 16 ≤ 0)
    : False := by
  by_cases hsplit : x 35 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node295 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hpath21 hpath22 hpath23 hpath24 hpath25 hpath26 hpath27 hpath28 hpath29 hpath30 hpath31 hpath32 hpath33 hpath34 hpath35 hpath36 hpath37 hpath38 hpath39 hsplit
  · have hr : 1 ≤ x 35 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node300 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hpath21 hpath22 hpath23 hpath24 hpath25 hpath26 hpath27 hpath28 hpath29 hpath30 hpath31 hpath32 hpath33 hpath34 hpath35 hpath36 hpath37 hpath38 hpath39 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node302 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 516)
    (hpath1 : 1 ≤ x 517)
    (hpath2 : 1 ≤ x 518)
    (hpath3 : 1 ≤ x 520)
    (hpath4 : 1 ≤ x 521)
    (hpath5 : 1 ≤ x 646)
    (hpath6 : 1 ≤ x 524)
    (hpath7 : 1 ≤ x 525)
    (hpath8 : 1 ≤ x 526)
    (hpath9 : 1 ≤ x 532)
    (hpath10 : 1 ≤ x 534)
    (hpath11 : 1 ≤ x 536)
    (hpath12 : 1 ≤ x 548)
    (hpath13 : 1 ≤ x 549)
    (hpath14 : 1 ≤ x 550)
    (hpath15 : 1 ≤ x 552)
    (hpath16 : 1 ≤ x 553)
    (hpath17 : 1 ≤ x 556)
    (hpath18 : 1 ≤ x 557)
    (hpath19 : 1 ≤ x 558)
    (hpath20 : 1 ≤ x 564)
    (hpath21 : 1 ≤ x 566)
    (hpath22 : 1 ≤ x 568)
    (hpath23 : 1 ≤ x 580)
    (hpath24 : 1 ≤ x 581)
    (hpath25 : 1 ≤ x 582)
    (hpath26 : 1 ≤ x 588)
    (hpath27 : 1 ≤ x 584)
    (hpath28 : 1 ≤ x 596)
    (hpath29 : 1 ≤ x 613)
    (hpath30 : 1 ≤ x 616)
    (hpath31 : 1 ≤ x 644)
    (hpath32 : 1 ≤ x 676)
    (hpath33 : 1 ≤ x 740)
    (hpath34 : 1 ≤ x 3)
    (hpath35 : 1 ≤ x 8)
    (hpath36 : 1 ≤ x 15)
    (hpath37 : 1 ≤ x 17)
    (hpath38 : 1 ≤ x 28)
    (hpath39 : 1 ≤ x 16)
    (hpath40 : x 78 ≤ 0)
    (hpath41 : x 35 ≤ 0)
    (hpath42 : x 36 ≤ 0)
    : False := by
  apply erdos1011_lp_n41_cond_s10a5l5_R509J229t2_leaf13 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12 | hbr13 | hbr14 | hbr15 | hbr16 | hbr17 | hbr18 | hbr19 | hbr20 | hbr21 | hbr22 | hbr23 | hbr24 | hbr25 | hbr26 | hbr27 | hbr28 | hbr29 | hbr30 | hbr31 | hbr32 | hbr33 | hbr34 | hbr35 | hbr36 | hbr37 | hbr38 | hbr39 | hbr40 | hbr41 | hbr42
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
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12 | hbr13 | hbr14 | hbr15 | hbr16 | hbr17 | hbr18 | hbr19 | hbr20 | hbr21 | hbr22 | hbr23 | hbr24 | hbr25 | hbr26 | hbr27 | hbr28 | hbr29 | hbr30 | hbr31 | hbr32 | hbr33 | hbr34 | hbr35 | hbr36 | hbr37 | hbr38 | hbr39 | hbr40 | hbr41 | hbr42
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
theorem erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node303 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 516)
    (hpath1 : 1 ≤ x 517)
    (hpath2 : 1 ≤ x 518)
    (hpath3 : 1 ≤ x 520)
    (hpath4 : 1 ≤ x 521)
    (hpath5 : 1 ≤ x 646)
    (hpath6 : 1 ≤ x 524)
    (hpath7 : 1 ≤ x 525)
    (hpath8 : 1 ≤ x 526)
    (hpath9 : 1 ≤ x 532)
    (hpath10 : 1 ≤ x 534)
    (hpath11 : 1 ≤ x 536)
    (hpath12 : 1 ≤ x 548)
    (hpath13 : 1 ≤ x 549)
    (hpath14 : 1 ≤ x 550)
    (hpath15 : 1 ≤ x 552)
    (hpath16 : 1 ≤ x 553)
    (hpath17 : 1 ≤ x 556)
    (hpath18 : 1 ≤ x 557)
    (hpath19 : 1 ≤ x 558)
    (hpath20 : 1 ≤ x 564)
    (hpath21 : 1 ≤ x 566)
    (hpath22 : 1 ≤ x 568)
    (hpath23 : 1 ≤ x 580)
    (hpath24 : 1 ≤ x 581)
    (hpath25 : 1 ≤ x 582)
    (hpath26 : 1 ≤ x 588)
    (hpath27 : 1 ≤ x 584)
    (hpath28 : 1 ≤ x 596)
    (hpath29 : 1 ≤ x 613)
    (hpath30 : 1 ≤ x 616)
    (hpath31 : 1 ≤ x 644)
    (hpath32 : 1 ≤ x 676)
    (hpath33 : 1 ≤ x 740)
    (hpath34 : 1 ≤ x 3)
    (hpath35 : 1 ≤ x 8)
    (hpath36 : 1 ≤ x 15)
    (hpath37 : 1 ≤ x 17)
    (hpath38 : 1 ≤ x 28)
    (hpath39 : 1 ≤ x 16)
    (hpath40 : x 78 ≤ 0)
    (hpath41 : x 35 ≤ 0)
    (hpath42 : 1 ≤ x 36)
    : False := by
  apply erdos1011_lp_n41_cond_s10a5l5_R509J229t2_leaf12 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12 | hbr13 | hbr14 | hbr15 | hbr16 | hbr17 | hbr18 | hbr19 | hbr20 | hbr21 | hbr22 | hbr23 | hbr24 | hbr25 | hbr26 | hbr27 | hbr28 | hbr29 | hbr30 | hbr31 | hbr32 | hbr33 | hbr34 | hbr35 | hbr36 | hbr37 | hbr38 | hbr39 | hbr40 | hbr41 | hbr42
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
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12 | hbr13 | hbr14 | hbr15 | hbr16 | hbr17 | hbr18 | hbr19 | hbr20 | hbr21 | hbr22 | hbr23 | hbr24 | hbr25 | hbr26 | hbr27 | hbr28 | hbr29 | hbr30 | hbr31 | hbr32 | hbr33 | hbr34 | hbr35 | hbr36 | hbr37 | hbr38 | hbr39 | hbr40 | hbr41 | hbr42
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

end ProofLab.Erdos1011N41
