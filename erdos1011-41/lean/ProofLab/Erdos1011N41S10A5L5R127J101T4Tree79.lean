import ProofLab.Erdos1011N41S10A5L5R127J101T4Leaves266
import ProofLab.Erdos1011N41S10A5L5R127J101T4Leaves267
import ProofLab.Erdos1011N41S10A5L5R127J101T4Leaves268

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_node632 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 596)
    (hpath1 : 1 ≤ x 613)
    (hpath2 : 1 ≤ x 616)
    (hpath3 : 1 ≤ x 644)
    (hpath4 : 1 ≤ x 630)
    (hpath5 : 1 ≤ x 676)
    (hpath6 : x 1464 ≤ 0)
    (hpath7 : x 1496 ≤ 0)
    (hpath8 : x 1588 ≤ 0)
    (hpath9 : x 1432 ≤ 0)
    (hpath10 : x 1428 ≤ 0)
    (hpath11 : x 1592 ≤ 0)
    (hpath12 : x 1460 ≤ 0)
    (hpath13 : x 1556 ≤ 0)
    (hpath14 : x 628 ≤ 0)
    (hpath15 : x 740 ≤ 0)
    (hpath16 : x 742 ≤ 0)
    (hpath17 : x 748 ≤ 0)
    (hpath18 : x 756 ≤ 0)
    (hpath19 : x 1300 ≤ 0)
    (hpath20 : x 1336 ≤ 0)
    (hpath21 : x 1368 ≤ 0)
    (hpath22 : x 1364 ≤ 0)
    (hpath23 : x 1304 ≤ 0)
    (hpath24 : x 1332 ≤ 0)
    (hpath25 : x 868 ≤ 0)
    (hpath26 : x 870 ≤ 0)
    (hpath27 : x 876 ≤ 0)
    (hpath28 : x 884 ≤ 0)
    (hpath29 : x 996 ≤ 0)
    (hpath30 : x 1350 ≤ 0)
    (hpath31 : x 1356 ≤ 0)
    (hpath32 : x 1293 ≤ 0)
    (hpath33 : x 1325 ≤ 0)
    (hpath34 : x 1357 ≤ 0)
    (hpath35 : x 1421 ≤ 0)
    (hpath36 : x 1478 ≤ 0)
    (hpath37 : x 1484 ≤ 0)
    (hpath38 : x 1492 ≤ 0)
    : False := by
  apply erdos1011_lp_n41_s10a5l5_R127J101t4_leaf536 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12 | hbr13 | hbr14 | hbr15 | hbr16 | hbr17 | hbr18 | hbr19 | hbr20 | hbr21 | hbr22 | hbr23 | hbr24 | hbr25 | hbr26 | hbr27 | hbr28 | hbr29 | hbr30 | hbr31 | hbr32 | hbr33 | hbr34 | hbr35 | hbr36 | hbr37 | hbr38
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
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12 | hbr13 | hbr14 | hbr15 | hbr16 | hbr17 | hbr18 | hbr19 | hbr20 | hbr21 | hbr22 | hbr23 | hbr24 | hbr25 | hbr26 | hbr27 | hbr28 | hbr29 | hbr30 | hbr31 | hbr32 | hbr33 | hbr34 | hbr35 | hbr36 | hbr37 | hbr38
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

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_node633 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 596)
    (hpath1 : 1 ≤ x 613)
    (hpath2 : 1 ≤ x 616)
    (hpath3 : 1 ≤ x 644)
    (hpath4 : 1 ≤ x 630)
    (hpath5 : 1 ≤ x 676)
    (hpath6 : x 1464 ≤ 0)
    (hpath7 : x 1496 ≤ 0)
    (hpath8 : x 1588 ≤ 0)
    (hpath9 : x 1432 ≤ 0)
    (hpath10 : x 1428 ≤ 0)
    (hpath11 : x 1592 ≤ 0)
    (hpath12 : x 1460 ≤ 0)
    (hpath13 : x 1556 ≤ 0)
    (hpath14 : x 628 ≤ 0)
    (hpath15 : x 740 ≤ 0)
    (hpath16 : x 742 ≤ 0)
    (hpath17 : x 748 ≤ 0)
    (hpath18 : x 756 ≤ 0)
    (hpath19 : x 1300 ≤ 0)
    (hpath20 : x 1336 ≤ 0)
    (hpath21 : x 1368 ≤ 0)
    (hpath22 : x 1364 ≤ 0)
    (hpath23 : x 1304 ≤ 0)
    (hpath24 : x 1332 ≤ 0)
    (hpath25 : x 868 ≤ 0)
    (hpath26 : x 870 ≤ 0)
    (hpath27 : x 876 ≤ 0)
    (hpath28 : x 884 ≤ 0)
    (hpath29 : x 996 ≤ 0)
    (hpath30 : x 1350 ≤ 0)
    (hpath31 : x 1356 ≤ 0)
    (hpath32 : x 1293 ≤ 0)
    (hpath33 : x 1325 ≤ 0)
    (hpath34 : x 1357 ≤ 0)
    (hpath35 : x 1421 ≤ 0)
    (hpath36 : x 1478 ≤ 0)
    (hpath37 : x 1484 ≤ 0)
    (hpath38 : 1 ≤ x 1492)
    (hpath39 : x 1420 ≤ 0)
    (hpath40 : x 1389 ≤ 0)
    (hpath41 : x 1908 ≤ 0)
    (hpath42 : x 1452 ≤ 0)
    (hpath43 : x 1453 ≤ 0)
    (hpath44 : x 2020 ≤ 0)
    (hpath45 : x 1766 ≤ 0)
    (hpath46 : x 1764 ≤ 0)
    (hpath47 : x 2030 ≤ 0)
    (hpath48 : x 2028 ≤ 0)
    (hpath49 : x 1774 ≤ 0)
    (hpath50 : x 1772 ≤ 0)
    (hpath51 : x 1892 ≤ 0)
    (hpath52 : x 1652 ≤ 0)
    (hpath53 : x 1646 ≤ 0)
    (hpath54 : x 1644 ≤ 0)
    (hpath55 : x 1638 ≤ 0)
    (hpath56 : x 1636 ≤ 0)
    (hpath57 : x 1485 ≤ 0)
    (hpath58 : x 1414 ≤ 0)
    (hpath59 : x 1517 ≤ 0)
    (hpath60 : x 1580 ≤ 0)
    (hpath61 : x 1902 ≤ 0)
    (hpath62 : x 1900 ≤ 0)
    (hpath63 : x 1548 ≤ 0)
    (hpath64 : x 1422 ≤ 0)
    (hpath65 : x 1894 ≤ 0)
    (hpath66 : x 1549 ≤ 0)
    (hpath67 : x 1581 ≤ 0)
    : False := by
  apply erdos1011_lp_n41_s10a5l5_R127J101t4_leaf535 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12 | hbr13 | hbr14 | hbr15 | hbr16 | hbr17 | hbr18 | hbr19 | hbr20 | hbr21 | hbr22 | hbr23 | hbr24 | hbr25 | hbr26 | hbr27 | hbr28 | hbr29 | hbr30 | hbr31 | hbr32 | hbr33 | hbr34 | hbr35 | hbr36 | hbr37 | hbr38 | hbr39 | hbr40 | hbr41 | hbr42 | hbr43 | hbr44 | hbr45 | hbr46 | hbr47 | hbr48 | hbr49 | hbr50 | hbr51 | hbr52 | hbr53 | hbr54 | hbr55 | hbr56 | hbr57 | hbr58 | hbr59 | hbr60 | hbr61 | hbr62 | hbr63 | hbr64 | hbr65 | hbr66 | hbr67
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
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12 | hbr13 | hbr14 | hbr15 | hbr16 | hbr17 | hbr18 | hbr19 | hbr20 | hbr21 | hbr22 | hbr23 | hbr24 | hbr25 | hbr26 | hbr27 | hbr28 | hbr29 | hbr30 | hbr31 | hbr32 | hbr33 | hbr34 | hbr35 | hbr36 | hbr37 | hbr38 | hbr39 | hbr40 | hbr41 | hbr42 | hbr43 | hbr44 | hbr45 | hbr46 | hbr47 | hbr48 | hbr49 | hbr50 | hbr51 | hbr52 | hbr53 | hbr54 | hbr55 | hbr56 | hbr57 | hbr58 | hbr59 | hbr60 | hbr61 | hbr62 | hbr63 | hbr64 | hbr65 | hbr66 | hbr67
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
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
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
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_node634 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 596)
    (hpath1 : 1 ≤ x 613)
    (hpath2 : 1 ≤ x 616)
    (hpath3 : 1 ≤ x 644)
    (hpath4 : 1 ≤ x 630)
    (hpath5 : 1 ≤ x 676)
    (hpath6 : x 1464 ≤ 0)
    (hpath7 : x 1496 ≤ 0)
    (hpath8 : x 1588 ≤ 0)
    (hpath9 : x 1432 ≤ 0)
    (hpath10 : x 1428 ≤ 0)
    (hpath11 : x 1592 ≤ 0)
    (hpath12 : x 1460 ≤ 0)
    (hpath13 : x 1556 ≤ 0)
    (hpath14 : x 628 ≤ 0)
    (hpath15 : x 740 ≤ 0)
    (hpath16 : x 742 ≤ 0)
    (hpath17 : x 748 ≤ 0)
    (hpath18 : x 756 ≤ 0)
    (hpath19 : x 1300 ≤ 0)
    (hpath20 : x 1336 ≤ 0)
    (hpath21 : x 1368 ≤ 0)
    (hpath22 : x 1364 ≤ 0)
    (hpath23 : x 1304 ≤ 0)
    (hpath24 : x 1332 ≤ 0)
    (hpath25 : x 868 ≤ 0)
    (hpath26 : x 870 ≤ 0)
    (hpath27 : x 876 ≤ 0)
    (hpath28 : x 884 ≤ 0)
    (hpath29 : x 996 ≤ 0)
    (hpath30 : x 1350 ≤ 0)
    (hpath31 : x 1356 ≤ 0)
    (hpath32 : x 1293 ≤ 0)
    (hpath33 : x 1325 ≤ 0)
    (hpath34 : x 1357 ≤ 0)
    (hpath35 : x 1421 ≤ 0)
    (hpath36 : x 1478 ≤ 0)
    (hpath37 : x 1484 ≤ 0)
    (hpath38 : 1 ≤ x 1492)
    (hpath39 : x 1420 ≤ 0)
    (hpath40 : x 1389 ≤ 0)
    (hpath41 : x 1908 ≤ 0)
    (hpath42 : x 1452 ≤ 0)
    (hpath43 : x 1453 ≤ 0)
    (hpath44 : x 2020 ≤ 0)
    (hpath45 : x 1766 ≤ 0)
    (hpath46 : x 1764 ≤ 0)
    (hpath47 : x 2030 ≤ 0)
    (hpath48 : x 2028 ≤ 0)
    (hpath49 : x 1774 ≤ 0)
    (hpath50 : x 1772 ≤ 0)
    (hpath51 : x 1892 ≤ 0)
    (hpath52 : x 1652 ≤ 0)
    (hpath53 : x 1646 ≤ 0)
    (hpath54 : x 1644 ≤ 0)
    (hpath55 : x 1638 ≤ 0)
    (hpath56 : x 1636 ≤ 0)
    (hpath57 : x 1485 ≤ 0)
    (hpath58 : x 1414 ≤ 0)
    (hpath59 : x 1517 ≤ 0)
    (hpath60 : x 1580 ≤ 0)
    (hpath61 : x 1902 ≤ 0)
    (hpath62 : x 1900 ≤ 0)
    (hpath63 : x 1548 ≤ 0)
    (hpath64 : x 1422 ≤ 0)
    (hpath65 : x 1894 ≤ 0)
    (hpath66 : x 1549 ≤ 0)
    (hpath67 : 1 ≤ x 1581)
    : False := by
  apply erdos1011_lp_n41_s10a5l5_R127J101t4_leaf534 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12 | hbr13 | hbr14 | hbr15 | hbr16 | hbr17 | hbr18 | hbr19 | hbr20 | hbr21 | hbr22 | hbr23 | hbr24 | hbr25 | hbr26 | hbr27 | hbr28 | hbr29 | hbr30 | hbr31 | hbr32 | hbr33 | hbr34 | hbr35 | hbr36 | hbr37 | hbr38 | hbr39 | hbr40 | hbr41 | hbr42 | hbr43 | hbr44 | hbr45 | hbr46 | hbr47 | hbr48 | hbr49 | hbr50 | hbr51 | hbr52 | hbr53 | hbr54 | hbr55 | hbr56 | hbr57 | hbr58 | hbr59 | hbr60 | hbr61 | hbr62 | hbr63 | hbr64 | hbr65 | hbr66 | hbr67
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
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12 | hbr13 | hbr14 | hbr15 | hbr16 | hbr17 | hbr18 | hbr19 | hbr20 | hbr21 | hbr22 | hbr23 | hbr24 | hbr25 | hbr26 | hbr27 | hbr28 | hbr29 | hbr30 | hbr31 | hbr32 | hbr33 | hbr34 | hbr35 | hbr36 | hbr37 | hbr38 | hbr39 | hbr40 | hbr41 | hbr42 | hbr43 | hbr44 | hbr45 | hbr46 | hbr47 | hbr48 | hbr49 | hbr50 | hbr51 | hbr52 | hbr53 | hbr54 | hbr55 | hbr56 | hbr57 | hbr58 | hbr59 | hbr60 | hbr61 | hbr62 | hbr63 | hbr64 | hbr65 | hbr66 | hbr67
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
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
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
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_node635 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 596)
    (hpath1 : 1 ≤ x 613)
    (hpath2 : 1 ≤ x 616)
    (hpath3 : 1 ≤ x 644)
    (hpath4 : 1 ≤ x 630)
    (hpath5 : 1 ≤ x 676)
    (hpath6 : x 1464 ≤ 0)
    (hpath7 : x 1496 ≤ 0)
    (hpath8 : x 1588 ≤ 0)
    (hpath9 : x 1432 ≤ 0)
    (hpath10 : x 1428 ≤ 0)
    (hpath11 : x 1592 ≤ 0)
    (hpath12 : x 1460 ≤ 0)
    (hpath13 : x 1556 ≤ 0)
    (hpath14 : x 628 ≤ 0)
    (hpath15 : x 740 ≤ 0)
    (hpath16 : x 742 ≤ 0)
    (hpath17 : x 748 ≤ 0)
    (hpath18 : x 756 ≤ 0)
    (hpath19 : x 1300 ≤ 0)
    (hpath20 : x 1336 ≤ 0)
    (hpath21 : x 1368 ≤ 0)
    (hpath22 : x 1364 ≤ 0)
    (hpath23 : x 1304 ≤ 0)
    (hpath24 : x 1332 ≤ 0)
    (hpath25 : x 868 ≤ 0)
    (hpath26 : x 870 ≤ 0)
    (hpath27 : x 876 ≤ 0)
    (hpath28 : x 884 ≤ 0)
    (hpath29 : x 996 ≤ 0)
    (hpath30 : x 1350 ≤ 0)
    (hpath31 : x 1356 ≤ 0)
    (hpath32 : x 1293 ≤ 0)
    (hpath33 : x 1325 ≤ 0)
    (hpath34 : x 1357 ≤ 0)
    (hpath35 : x 1421 ≤ 0)
    (hpath36 : x 1478 ≤ 0)
    (hpath37 : x 1484 ≤ 0)
    (hpath38 : 1 ≤ x 1492)
    (hpath39 : x 1420 ≤ 0)
    (hpath40 : x 1389 ≤ 0)
    (hpath41 : x 1908 ≤ 0)
    (hpath42 : x 1452 ≤ 0)
    (hpath43 : x 1453 ≤ 0)
    (hpath44 : x 2020 ≤ 0)
    (hpath45 : x 1766 ≤ 0)
    (hpath46 : x 1764 ≤ 0)
    (hpath47 : x 2030 ≤ 0)
    (hpath48 : x 2028 ≤ 0)
    (hpath49 : x 1774 ≤ 0)
    (hpath50 : x 1772 ≤ 0)
    (hpath51 : x 1892 ≤ 0)
    (hpath52 : x 1652 ≤ 0)
    (hpath53 : x 1646 ≤ 0)
    (hpath54 : x 1644 ≤ 0)
    (hpath55 : x 1638 ≤ 0)
    (hpath56 : x 1636 ≤ 0)
    (hpath57 : x 1485 ≤ 0)
    (hpath58 : x 1414 ≤ 0)
    (hpath59 : x 1517 ≤ 0)
    (hpath60 : x 1580 ≤ 0)
    (hpath61 : x 1902 ≤ 0)
    (hpath62 : x 1900 ≤ 0)
    (hpath63 : x 1548 ≤ 0)
    (hpath64 : x 1422 ≤ 0)
    (hpath65 : x 1894 ≤ 0)
    (hpath66 : x 1549 ≤ 0)
    : False := by
  by_cases hsplit : x 1581 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R127J101t4_node633 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hpath21 hpath22 hpath23 hpath24 hpath25 hpath26 hpath27 hpath28 hpath29 hpath30 hpath31 hpath32 hpath33 hpath34 hpath35 hpath36 hpath37 hpath38 hpath39 hpath40 hpath41 hpath42 hpath43 hpath44 hpath45 hpath46 hpath47 hpath48 hpath49 hpath50 hpath51 hpath52 hpath53 hpath54 hpath55 hpath56 hpath57 hpath58 hpath59 hpath60 hpath61 hpath62 hpath63 hpath64 hpath65 hpath66 hsplit
  · have hr : 1 ≤ x 1581 := by omega
    exact erdos1011_lp_n41_s10a5l5_R127J101t4_node634 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hpath21 hpath22 hpath23 hpath24 hpath25 hpath26 hpath27 hpath28 hpath29 hpath30 hpath31 hpath32 hpath33 hpath34 hpath35 hpath36 hpath37 hpath38 hpath39 hpath40 hpath41 hpath42 hpath43 hpath44 hpath45 hpath46 hpath47 hpath48 hpath49 hpath50 hpath51 hpath52 hpath53 hpath54 hpath55 hpath56 hpath57 hpath58 hpath59 hpath60 hpath61 hpath62 hpath63 hpath64 hpath65 hpath66 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_node636 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 596)
    (hpath1 : 1 ≤ x 613)
    (hpath2 : 1 ≤ x 616)
    (hpath3 : 1 ≤ x 644)
    (hpath4 : 1 ≤ x 630)
    (hpath5 : 1 ≤ x 676)
    (hpath6 : x 1464 ≤ 0)
    (hpath7 : x 1496 ≤ 0)
    (hpath8 : x 1588 ≤ 0)
    (hpath9 : x 1432 ≤ 0)
    (hpath10 : x 1428 ≤ 0)
    (hpath11 : x 1592 ≤ 0)
    (hpath12 : x 1460 ≤ 0)
    (hpath13 : x 1556 ≤ 0)
    (hpath14 : x 628 ≤ 0)
    (hpath15 : x 740 ≤ 0)
    (hpath16 : x 742 ≤ 0)
    (hpath17 : x 748 ≤ 0)
    (hpath18 : x 756 ≤ 0)
    (hpath19 : x 1300 ≤ 0)
    (hpath20 : x 1336 ≤ 0)
    (hpath21 : x 1368 ≤ 0)
    (hpath22 : x 1364 ≤ 0)
    (hpath23 : x 1304 ≤ 0)
    (hpath24 : x 1332 ≤ 0)
    (hpath25 : x 868 ≤ 0)
    (hpath26 : x 870 ≤ 0)
    (hpath27 : x 876 ≤ 0)
    (hpath28 : x 884 ≤ 0)
    (hpath29 : x 996 ≤ 0)
    (hpath30 : x 1350 ≤ 0)
    (hpath31 : x 1356 ≤ 0)
    (hpath32 : x 1293 ≤ 0)
    (hpath33 : x 1325 ≤ 0)
    (hpath34 : x 1357 ≤ 0)
    (hpath35 : x 1421 ≤ 0)
    (hpath36 : x 1478 ≤ 0)
    (hpath37 : x 1484 ≤ 0)
    (hpath38 : 1 ≤ x 1492)
    (hpath39 : x 1420 ≤ 0)
    (hpath40 : x 1389 ≤ 0)
    (hpath41 : x 1908 ≤ 0)
    (hpath42 : x 1452 ≤ 0)
    (hpath43 : x 1453 ≤ 0)
    (hpath44 : x 2020 ≤ 0)
    (hpath45 : x 1766 ≤ 0)
    (hpath46 : x 1764 ≤ 0)
    (hpath47 : x 2030 ≤ 0)
    (hpath48 : x 2028 ≤ 0)
    (hpath49 : x 1774 ≤ 0)
    (hpath50 : x 1772 ≤ 0)
    (hpath51 : x 1892 ≤ 0)
    (hpath52 : x 1652 ≤ 0)
    (hpath53 : x 1646 ≤ 0)
    (hpath54 : x 1644 ≤ 0)
    (hpath55 : x 1638 ≤ 0)
    (hpath56 : x 1636 ≤ 0)
    (hpath57 : x 1485 ≤ 0)
    (hpath58 : x 1414 ≤ 0)
    (hpath59 : x 1517 ≤ 0)
    (hpath60 : x 1580 ≤ 0)
    (hpath61 : x 1902 ≤ 0)
    (hpath62 : x 1900 ≤ 0)
    (hpath63 : x 1548 ≤ 0)
    (hpath64 : x 1422 ≤ 0)
    (hpath65 : x 1894 ≤ 0)
    (hpath66 : 1 ≤ x 1549)
    : False := by
  apply erdos1011_lp_n41_s10a5l5_R127J101t4_leaf533 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12 | hbr13 | hbr14 | hbr15 | hbr16 | hbr17 | hbr18 | hbr19 | hbr20 | hbr21 | hbr22 | hbr23 | hbr24 | hbr25 | hbr26 | hbr27 | hbr28 | hbr29 | hbr30 | hbr31 | hbr32 | hbr33 | hbr34 | hbr35 | hbr36 | hbr37 | hbr38 | hbr39 | hbr40 | hbr41 | hbr42 | hbr43 | hbr44 | hbr45 | hbr46 | hbr47 | hbr48 | hbr49 | hbr50 | hbr51 | hbr52 | hbr53 | hbr54 | hbr55 | hbr56 | hbr57 | hbr58 | hbr59 | hbr60 | hbr61 | hbr62 | hbr63 | hbr64 | hbr65 | hbr66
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
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12 | hbr13 | hbr14 | hbr15 | hbr16 | hbr17 | hbr18 | hbr19 | hbr20 | hbr21 | hbr22 | hbr23 | hbr24 | hbr25 | hbr26 | hbr27 | hbr28 | hbr29 | hbr30 | hbr31 | hbr32 | hbr33 | hbr34 | hbr35 | hbr36 | hbr37 | hbr38 | hbr39 | hbr40 | hbr41 | hbr42 | hbr43 | hbr44 | hbr45 | hbr46 | hbr47 | hbr48 | hbr49 | hbr50 | hbr51 | hbr52 | hbr53 | hbr54 | hbr55 | hbr56 | hbr57 | hbr58 | hbr59 | hbr60 | hbr61 | hbr62 | hbr63 | hbr64 | hbr65 | hbr66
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
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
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
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_node637 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 596)
    (hpath1 : 1 ≤ x 613)
    (hpath2 : 1 ≤ x 616)
    (hpath3 : 1 ≤ x 644)
    (hpath4 : 1 ≤ x 630)
    (hpath5 : 1 ≤ x 676)
    (hpath6 : x 1464 ≤ 0)
    (hpath7 : x 1496 ≤ 0)
    (hpath8 : x 1588 ≤ 0)
    (hpath9 : x 1432 ≤ 0)
    (hpath10 : x 1428 ≤ 0)
    (hpath11 : x 1592 ≤ 0)
    (hpath12 : x 1460 ≤ 0)
    (hpath13 : x 1556 ≤ 0)
    (hpath14 : x 628 ≤ 0)
    (hpath15 : x 740 ≤ 0)
    (hpath16 : x 742 ≤ 0)
    (hpath17 : x 748 ≤ 0)
    (hpath18 : x 756 ≤ 0)
    (hpath19 : x 1300 ≤ 0)
    (hpath20 : x 1336 ≤ 0)
    (hpath21 : x 1368 ≤ 0)
    (hpath22 : x 1364 ≤ 0)
    (hpath23 : x 1304 ≤ 0)
    (hpath24 : x 1332 ≤ 0)
    (hpath25 : x 868 ≤ 0)
    (hpath26 : x 870 ≤ 0)
    (hpath27 : x 876 ≤ 0)
    (hpath28 : x 884 ≤ 0)
    (hpath29 : x 996 ≤ 0)
    (hpath30 : x 1350 ≤ 0)
    (hpath31 : x 1356 ≤ 0)
    (hpath32 : x 1293 ≤ 0)
    (hpath33 : x 1325 ≤ 0)
    (hpath34 : x 1357 ≤ 0)
    (hpath35 : x 1421 ≤ 0)
    (hpath36 : x 1478 ≤ 0)
    (hpath37 : x 1484 ≤ 0)
    (hpath38 : 1 ≤ x 1492)
    (hpath39 : x 1420 ≤ 0)
    (hpath40 : x 1389 ≤ 0)
    (hpath41 : x 1908 ≤ 0)
    (hpath42 : x 1452 ≤ 0)
    (hpath43 : x 1453 ≤ 0)
    (hpath44 : x 2020 ≤ 0)
    (hpath45 : x 1766 ≤ 0)
    (hpath46 : x 1764 ≤ 0)
    (hpath47 : x 2030 ≤ 0)
    (hpath48 : x 2028 ≤ 0)
    (hpath49 : x 1774 ≤ 0)
    (hpath50 : x 1772 ≤ 0)
    (hpath51 : x 1892 ≤ 0)
    (hpath52 : x 1652 ≤ 0)
    (hpath53 : x 1646 ≤ 0)
    (hpath54 : x 1644 ≤ 0)
    (hpath55 : x 1638 ≤ 0)
    (hpath56 : x 1636 ≤ 0)
    (hpath57 : x 1485 ≤ 0)
    (hpath58 : x 1414 ≤ 0)
    (hpath59 : x 1517 ≤ 0)
    (hpath60 : x 1580 ≤ 0)
    (hpath61 : x 1902 ≤ 0)
    (hpath62 : x 1900 ≤ 0)
    (hpath63 : x 1548 ≤ 0)
    (hpath64 : x 1422 ≤ 0)
    (hpath65 : x 1894 ≤ 0)
    : False := by
  by_cases hsplit : x 1549 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R127J101t4_node635 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hpath21 hpath22 hpath23 hpath24 hpath25 hpath26 hpath27 hpath28 hpath29 hpath30 hpath31 hpath32 hpath33 hpath34 hpath35 hpath36 hpath37 hpath38 hpath39 hpath40 hpath41 hpath42 hpath43 hpath44 hpath45 hpath46 hpath47 hpath48 hpath49 hpath50 hpath51 hpath52 hpath53 hpath54 hpath55 hpath56 hpath57 hpath58 hpath59 hpath60 hpath61 hpath62 hpath63 hpath64 hpath65 hsplit
  · have hr : 1 ≤ x 1549 := by omega
    exact erdos1011_lp_n41_s10a5l5_R127J101t4_node636 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hpath21 hpath22 hpath23 hpath24 hpath25 hpath26 hpath27 hpath28 hpath29 hpath30 hpath31 hpath32 hpath33 hpath34 hpath35 hpath36 hpath37 hpath38 hpath39 hpath40 hpath41 hpath42 hpath43 hpath44 hpath45 hpath46 hpath47 hpath48 hpath49 hpath50 hpath51 hpath52 hpath53 hpath54 hpath55 hpath56 hpath57 hpath58 hpath59 hpath60 hpath61 hpath62 hpath63 hpath64 hpath65 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_node638 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 596)
    (hpath1 : 1 ≤ x 613)
    (hpath2 : 1 ≤ x 616)
    (hpath3 : 1 ≤ x 644)
    (hpath4 : 1 ≤ x 630)
    (hpath5 : 1 ≤ x 676)
    (hpath6 : x 1464 ≤ 0)
    (hpath7 : x 1496 ≤ 0)
    (hpath8 : x 1588 ≤ 0)
    (hpath9 : x 1432 ≤ 0)
    (hpath10 : x 1428 ≤ 0)
    (hpath11 : x 1592 ≤ 0)
    (hpath12 : x 1460 ≤ 0)
    (hpath13 : x 1556 ≤ 0)
    (hpath14 : x 628 ≤ 0)
    (hpath15 : x 740 ≤ 0)
    (hpath16 : x 742 ≤ 0)
    (hpath17 : x 748 ≤ 0)
    (hpath18 : x 756 ≤ 0)
    (hpath19 : x 1300 ≤ 0)
    (hpath20 : x 1336 ≤ 0)
    (hpath21 : x 1368 ≤ 0)
    (hpath22 : x 1364 ≤ 0)
    (hpath23 : x 1304 ≤ 0)
    (hpath24 : x 1332 ≤ 0)
    (hpath25 : x 868 ≤ 0)
    (hpath26 : x 870 ≤ 0)
    (hpath27 : x 876 ≤ 0)
    (hpath28 : x 884 ≤ 0)
    (hpath29 : x 996 ≤ 0)
    (hpath30 : x 1350 ≤ 0)
    (hpath31 : x 1356 ≤ 0)
    (hpath32 : x 1293 ≤ 0)
    (hpath33 : x 1325 ≤ 0)
    (hpath34 : x 1357 ≤ 0)
    (hpath35 : x 1421 ≤ 0)
    (hpath36 : x 1478 ≤ 0)
    (hpath37 : x 1484 ≤ 0)
    (hpath38 : 1 ≤ x 1492)
    (hpath39 : x 1420 ≤ 0)
    (hpath40 : x 1389 ≤ 0)
    (hpath41 : x 1908 ≤ 0)
    (hpath42 : x 1452 ≤ 0)
    (hpath43 : x 1453 ≤ 0)
    (hpath44 : x 2020 ≤ 0)
    (hpath45 : x 1766 ≤ 0)
    (hpath46 : x 1764 ≤ 0)
    (hpath47 : x 2030 ≤ 0)
    (hpath48 : x 2028 ≤ 0)
    (hpath49 : x 1774 ≤ 0)
    (hpath50 : x 1772 ≤ 0)
    (hpath51 : x 1892 ≤ 0)
    (hpath52 : x 1652 ≤ 0)
    (hpath53 : x 1646 ≤ 0)
    (hpath54 : x 1644 ≤ 0)
    (hpath55 : x 1638 ≤ 0)
    (hpath56 : x 1636 ≤ 0)
    (hpath57 : x 1485 ≤ 0)
    (hpath58 : x 1414 ≤ 0)
    (hpath59 : x 1517 ≤ 0)
    (hpath60 : x 1580 ≤ 0)
    (hpath61 : x 1902 ≤ 0)
    (hpath62 : x 1900 ≤ 0)
    (hpath63 : x 1548 ≤ 0)
    (hpath64 : x 1422 ≤ 0)
    (hpath65 : 1 ≤ x 1894)
    : False := by
  apply erdos1011_lp_n41_s10a5l5_R127J101t4_leaf532 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12 | hbr13 | hbr14 | hbr15 | hbr16 | hbr17 | hbr18 | hbr19 | hbr20 | hbr21 | hbr22 | hbr23 | hbr24 | hbr25 | hbr26 | hbr27 | hbr28 | hbr29 | hbr30 | hbr31 | hbr32 | hbr33 | hbr34 | hbr35 | hbr36 | hbr37 | hbr38 | hbr39 | hbr40 | hbr41 | hbr42 | hbr43 | hbr44 | hbr45 | hbr46 | hbr47 | hbr48 | hbr49 | hbr50 | hbr51 | hbr52 | hbr53 | hbr54 | hbr55 | hbr56 | hbr57 | hbr58 | hbr59 | hbr60 | hbr61 | hbr62 | hbr63 | hbr64 | hbr65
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
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12 | hbr13 | hbr14 | hbr15 | hbr16 | hbr17 | hbr18 | hbr19 | hbr20 | hbr21 | hbr22 | hbr23 | hbr24 | hbr25 | hbr26 | hbr27 | hbr28 | hbr29 | hbr30 | hbr31 | hbr32 | hbr33 | hbr34 | hbr35 | hbr36 | hbr37 | hbr38 | hbr39 | hbr40 | hbr41 | hbr42 | hbr43 | hbr44 | hbr45 | hbr46 | hbr47 | hbr48 | hbr49 | hbr50 | hbr51 | hbr52 | hbr53 | hbr54 | hbr55 | hbr56 | hbr57 | hbr58 | hbr59 | hbr60 | hbr61 | hbr62 | hbr63 | hbr64 | hbr65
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
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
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
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_node639 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 596)
    (hpath1 : 1 ≤ x 613)
    (hpath2 : 1 ≤ x 616)
    (hpath3 : 1 ≤ x 644)
    (hpath4 : 1 ≤ x 630)
    (hpath5 : 1 ≤ x 676)
    (hpath6 : x 1464 ≤ 0)
    (hpath7 : x 1496 ≤ 0)
    (hpath8 : x 1588 ≤ 0)
    (hpath9 : x 1432 ≤ 0)
    (hpath10 : x 1428 ≤ 0)
    (hpath11 : x 1592 ≤ 0)
    (hpath12 : x 1460 ≤ 0)
    (hpath13 : x 1556 ≤ 0)
    (hpath14 : x 628 ≤ 0)
    (hpath15 : x 740 ≤ 0)
    (hpath16 : x 742 ≤ 0)
    (hpath17 : x 748 ≤ 0)
    (hpath18 : x 756 ≤ 0)
    (hpath19 : x 1300 ≤ 0)
    (hpath20 : x 1336 ≤ 0)
    (hpath21 : x 1368 ≤ 0)
    (hpath22 : x 1364 ≤ 0)
    (hpath23 : x 1304 ≤ 0)
    (hpath24 : x 1332 ≤ 0)
    (hpath25 : x 868 ≤ 0)
    (hpath26 : x 870 ≤ 0)
    (hpath27 : x 876 ≤ 0)
    (hpath28 : x 884 ≤ 0)
    (hpath29 : x 996 ≤ 0)
    (hpath30 : x 1350 ≤ 0)
    (hpath31 : x 1356 ≤ 0)
    (hpath32 : x 1293 ≤ 0)
    (hpath33 : x 1325 ≤ 0)
    (hpath34 : x 1357 ≤ 0)
    (hpath35 : x 1421 ≤ 0)
    (hpath36 : x 1478 ≤ 0)
    (hpath37 : x 1484 ≤ 0)
    (hpath38 : 1 ≤ x 1492)
    (hpath39 : x 1420 ≤ 0)
    (hpath40 : x 1389 ≤ 0)
    (hpath41 : x 1908 ≤ 0)
    (hpath42 : x 1452 ≤ 0)
    (hpath43 : x 1453 ≤ 0)
    (hpath44 : x 2020 ≤ 0)
    (hpath45 : x 1766 ≤ 0)
    (hpath46 : x 1764 ≤ 0)
    (hpath47 : x 2030 ≤ 0)
    (hpath48 : x 2028 ≤ 0)
    (hpath49 : x 1774 ≤ 0)
    (hpath50 : x 1772 ≤ 0)
    (hpath51 : x 1892 ≤ 0)
    (hpath52 : x 1652 ≤ 0)
    (hpath53 : x 1646 ≤ 0)
    (hpath54 : x 1644 ≤ 0)
    (hpath55 : x 1638 ≤ 0)
    (hpath56 : x 1636 ≤ 0)
    (hpath57 : x 1485 ≤ 0)
    (hpath58 : x 1414 ≤ 0)
    (hpath59 : x 1517 ≤ 0)
    (hpath60 : x 1580 ≤ 0)
    (hpath61 : x 1902 ≤ 0)
    (hpath62 : x 1900 ≤ 0)
    (hpath63 : x 1548 ≤ 0)
    (hpath64 : x 1422 ≤ 0)
    : False := by
  by_cases hsplit : x 1894 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R127J101t4_node637 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hpath21 hpath22 hpath23 hpath24 hpath25 hpath26 hpath27 hpath28 hpath29 hpath30 hpath31 hpath32 hpath33 hpath34 hpath35 hpath36 hpath37 hpath38 hpath39 hpath40 hpath41 hpath42 hpath43 hpath44 hpath45 hpath46 hpath47 hpath48 hpath49 hpath50 hpath51 hpath52 hpath53 hpath54 hpath55 hpath56 hpath57 hpath58 hpath59 hpath60 hpath61 hpath62 hpath63 hpath64 hsplit
  · have hr : 1 ≤ x 1894 := by omega
    exact erdos1011_lp_n41_s10a5l5_R127J101t4_node638 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hpath21 hpath22 hpath23 hpath24 hpath25 hpath26 hpath27 hpath28 hpath29 hpath30 hpath31 hpath32 hpath33 hpath34 hpath35 hpath36 hpath37 hpath38 hpath39 hpath40 hpath41 hpath42 hpath43 hpath44 hpath45 hpath46 hpath47 hpath48 hpath49 hpath50 hpath51 hpath52 hpath53 hpath54 hpath55 hpath56 hpath57 hpath58 hpath59 hpath60 hpath61 hpath62 hpath63 hpath64 hr


end ProofLab.Erdos1011N41
