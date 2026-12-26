import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range818Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range818Table : List Erdos1011PriceWitness := [
  ⟨818, 2, 8, 6, 38⟩,
  ⟨818, 16, 8, 8, 40⟩,
  ⟨818, 18, 6, 6, 64⟩,
  ⟨818, 32, 8, 8, 40⟩,
  ⟨818, 34, 6, 8, 64⟩,
  ⟨818, 256, 8, 6, 38⟩,
  ⟨818, 258, 8, 6, 62⟩,
  ⟨818, 272, 6, 8, 64⟩,
  ⟨818, 274, 6, 8, 72⟩,
  ⟨818, 288, 6, 6, 64⟩,
  ⟨818, 290, 6, 8, 72⟩,
  ⟨818, 512, 6, 8, 40⟩,
  ⟨818, 514, 6, 8, 60⟩,
  ⟨818, 528, 6, 8, 60⟩,
  ⟨818, 530, 6, 8, 68⟩,
  ⟨818, 544, 6, 8, 60⟩,
  ⟨818, 546, 6, 8, 70⟩,
  ⟨818, 768, 6, 8, 60⟩,
  ⟨818, 770, 6, 8, 70⟩,
  ⟨818, 784, 6, 8, 70⟩,
  ⟨818, 786, 6, 10, 68⟩,
  ⟨818, 800, 6, 8, 68⟩,
  ⟨818, 802, 6, 10, 68⟩,
  ⟨819, 1, 6, 6, 36⟩,
  ⟨819, 2, 6, 6, 36⟩,
  ⟨819, 16, 6, 6, 36⟩,
  ⟨819, 17, 6, 6, 64⟩,
  ⟨819, 18, 6, 6, 60⟩,
  ⟨819, 32, 6, 6, 36⟩,
  ⟨819, 33, 6, 6, 64⟩,
  ⟨819, 34, 6, 6, 62⟩,
  ⟨819, 256, 6, 6, 36⟩,
  ⟨819, 258, 6, 6, 62⟩,
  ⟨819, 272, 6, 6, 62⟩,
  ⟨819, 274, 6, 6, 78⟩,
  ⟨819, 288, 6, 6, 60⟩,
  ⟨819, 290, 6, 6, 78⟩,
  ⟨819, 512, 6, 6, 36⟩,
  ⟨819, 513, 4, 8, 64⟩,
  ⟨819, 514, 6, 6, 64⟩,
  ⟨819, 528, 6, 6, 64⟩,
  ⟨819, 529, 4, 8, 76⟩,
  ⟨819, 530, 4, 8, 76⟩,
  ⟨819, 544, 6, 6, 64⟩,
  ⟨819, 545, 4, 8, 76⟩,
  ⟨819, 546, 4, 8, 78⟩,
  ⟨819, 768, 6, 6, 64⟩,
  ⟨819, 770, 4, 8, 78⟩,
  ⟨819, 784, 4, 8, 78⟩,
  ⟨819, 786, 4, 8, 82⟩,
  ⟨819, 800, 4, 8, 76⟩,
  ⟨819, 802, 4, 8, 82⟩,
  ⟨820, 4, 8, 6, 38⟩,
  ⟨820, 16, 8, 6, 38⟩,
  ⟨820, 20, 8, 6, 64⟩,
  ⟨820, 32, 8, 8, 40⟩,
  ⟨820, 36, 6, 8, 62⟩,
  ⟨820, 256, 8, 6, 40⟩,
  ⟨820, 260, 6, 6, 62⟩,
  ⟨820, 272, 6, 6, 64⟩,
  ⟨820, 276, 6, 8, 72⟩,
  ⟨820, 288, 6, 8, 60⟩,
  ⟨820, 292, 6, 8, 68⟩,
  ⟨820, 512, 6, 8, 38⟩,
  ⟨820, 516, 6, 8, 58⟩,
  ⟨820, 528, 6, 8, 58⟩,
  ⟨820, 532, 6, 8, 70⟩,
  ⟨820, 544, 6, 8, 58⟩,
  ⟨820, 548, 6, 8, 68⟩,
  ⟨820, 768, 6, 8, 58⟩,
  ⟨820, 772, 6, 8, 66⟩,
  ⟨820, 784, 6, 8, 68⟩,
  ⟨820, 788, 6, 10, 68⟩,
  ⟨820, 800, 4, 10, 66⟩,
  ⟨820, 804, 4, 10, 64⟩]

theorem erdos1011PriceS10A5L9Range818Keys : erdos1011PriceS10A5L9Range818Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range818Domain 818 3 := by decide +kernel

theorem erdos1011PriceS10A5L9Range818Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range818Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range818 {R J : Nat}
    (hR : 818 ≤ R ∧ R < 821) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range818Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range818Keys erdos1011PriceS10A5L9Range818Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range818
