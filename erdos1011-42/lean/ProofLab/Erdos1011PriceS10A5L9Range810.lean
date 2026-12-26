import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range810Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range810Table : List Erdos1011PriceWitness := [
  ⟨810, 2, 8, 6, 42⟩,
  ⟨810, 8, 8, 6, 42⟩,
  ⟨810, 10, 8, 6, 64⟩,
  ⟨810, 32, 8, 6, 44⟩,
  ⟨810, 34, 8, 6, 66⟩,
  ⟨810, 40, 8, 6, 68⟩,
  ⟨810, 42, 8, 6, 76⟩,
  ⟨810, 256, 8, 6, 44⟩,
  ⟨810, 258, 8, 6, 68⟩,
  ⟨810, 264, 8, 6, 66⟩,
  ⟨810, 266, 8, 6, 76⟩,
  ⟨810, 288, 8, 6, 68⟩,
  ⟨810, 290, 8, 6, 76⟩,
  ⟨810, 296, 8, 6, 76⟩,
  ⟨810, 298, 8, 8, 68⟩,
  ⟨810, 512, 6, 10, 38⟩,
  ⟨810, 514, 6, 8, 60⟩,
  ⟨810, 520, 6, 8, 60⟩,
  ⟨810, 522, 6, 8, 68⟩,
  ⟨810, 544, 6, 10, 58⟩,
  ⟨810, 546, 4, 8, 68⟩,
  ⟨810, 552, 4, 10, 68⟩,
  ⟨810, 554, 4, 10, 66⟩,
  ⟨810, 768, 6, 10, 58⟩,
  ⟨810, 770, 4, 10, 68⟩,
  ⟨810, 776, 4, 8, 68⟩,
  ⟨810, 778, 4, 10, 66⟩,
  ⟨810, 800, 4, 10, 62⟩,
  ⟨810, 802, 4, 10, 60⟩,
  ⟨810, 808, 4, 10, 60⟩,
  ⟨810, 810, 0, 10, 50⟩,
  ⟨811, 1, 6, 8, 44⟩,
  ⟨811, 2, 6, 6, 46⟩,
  ⟨811, 8, 6, 4, 44⟩,
  ⟨811, 9, 6, 6, 70⟩,
  ⟨811, 10, 6, 6, 70⟩,
  ⟨811, 32, 6, 4, 46⟩,
  ⟨811, 33, 6, 8, 70⟩,
  ⟨811, 34, 6, 6, 70⟩,
  ⟨811, 40, 6, 4, 70⟩,
  ⟨811, 41, 6, 8, 84⟩,
  ⟨811, 42, 6, 6, 84⟩,
  ⟨811, 256, 6, 6, 46⟩,
  ⟨811, 258, 6, 6, 72⟩,
  ⟨811, 264, 6, 6, 70⟩,
  ⟨811, 266, 6, 6, 86⟩,
  ⟨811, 288, 6, 6, 70⟩,
  ⟨811, 290, 6, 6, 84⟩,
  ⟨811, 296, 6, 6, 82⟩,
  ⟨811, 298, 6, 8, 88⟩,
  ⟨811, 512, 6, 8, 44⟩,
  ⟨811, 513, 4, 8, 68⟩,
  ⟨811, 514, 6, 8, 70⟩,
  ⟨811, 520, 6, 6, 70⟩,
  ⟨811, 521, 4, 8, 80⟩,
  ⟨811, 522, 6, 8, 84⟩,
  ⟨811, 544, 6, 8, 70⟩,
  ⟨811, 545, 4, 8, 80⟩,
  ⟨811, 546, 6, 8, 84⟩,
  ⟨811, 552, 6, 8, 84⟩,
  ⟨811, 553, 4, 8, 86⟩,
  ⟨811, 554, 6, 8, 88⟩,
  ⟨811, 768, 6, 8, 70⟩,
  ⟨811, 770, 4, 8, 84⟩,
  ⟨811, 776, 6, 8, 84⟩,
  ⟨811, 778, 4, 8, 90⟩,
  ⟨811, 800, 4, 8, 84⟩,
  ⟨811, 802, 4, 8, 86⟩,
  ⟨811, 808, 6, 8, 86⟩,
  ⟨811, 810, 6, 8, 84⟩]

theorem erdos1011PriceS10A5L9Range810Keys : erdos1011PriceS10A5L9Range810Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range810Domain 810 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range810Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range810Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range810 {R J : Nat}
    (hR : 810 ≤ R ∧ R < 812) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range810Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range810Keys erdos1011PriceS10A5L9Range810Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range810
