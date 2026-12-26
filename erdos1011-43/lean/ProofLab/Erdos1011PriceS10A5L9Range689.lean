import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range689Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range689Table : List Erdos1011PriceWitness := [
  ⟨689, 1, 8, 6, 40⟩,
  ⟨689, 16, 8, 8, 42⟩,
  ⟨689, 17, 8, 8, 66⟩,
  ⟨689, 32, 8, 6, 42⟩,
  ⟨689, 33, 8, 6, 64⟩,
  ⟨689, 128, 8, 4, 40⟩,
  ⟨689, 129, 8, 6, 62⟩,
  ⟨689, 144, 8, 6, 66⟩,
  ⟨689, 145, 8, 8, 74⟩,
  ⟨689, 160, 8, 6, 66⟩,
  ⟨689, 161, 8, 8, 74⟩,
  ⟨689, 512, 6, 8, 40⟩,
  ⟨689, 513, 6, 8, 60⟩,
  ⟨689, 528, 6, 10, 58⟩,
  ⟨689, 529, 4, 10, 68⟩,
  ⟨689, 544, 6, 8, 60⟩,
  ⟨689, 545, 6, 8, 68⟩,
  ⟨689, 640, 6, 8, 60⟩,
  ⟨689, 641, 6, 8, 68⟩,
  ⟨689, 656, 6, 8, 68⟩,
  ⟨689, 657, 6, 10, 66⟩,
  ⟨689, 672, 6, 8, 70⟩,
  ⟨689, 673, 6, 10, 68⟩,
  ⟨690, 2, 8, 6, 40⟩,
  ⟨690, 16, 8, 8, 40⟩,
  ⟨690, 18, 6, 8, 60⟩,
  ⟨690, 32, 8, 6, 38⟩,
  ⟨690, 34, 6, 6, 64⟩,
  ⟨690, 128, 8, 6, 38⟩,
  ⟨690, 130, 6, 6, 62⟩,
  ⟨690, 144, 6, 8, 62⟩,
  ⟨690, 146, 6, 8, 68⟩,
  ⟨690, 160, 8, 6, 64⟩,
  ⟨690, 162, 6, 8, 72⟩,
  ⟨690, 512, 6, 8, 38⟩,
  ⟨690, 514, 6, 8, 58⟩,
  ⟨690, 528, 6, 8, 58⟩,
  ⟨690, 530, 4, 10, 66⟩,
  ⟨690, 544, 6, 8, 58⟩,
  ⟨690, 546, 6, 8, 68⟩,
  ⟨690, 640, 6, 8, 58⟩,
  ⟨690, 642, 6, 8, 66⟩,
  ⟨690, 656, 6, 8, 68⟩,
  ⟨690, 658, 4, 10, 64⟩,
  ⟨690, 672, 6, 8, 70⟩,
  ⟨690, 674, 6, 10, 68⟩]

theorem erdos1011PriceS10A5L9Range689Keys : erdos1011PriceS10A5L9Range689Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range689Domain 689 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range689Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range689Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range689 {R J : Nat}
    (hR : 689 ≤ R ∧ R < 691) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range689Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range689Keys erdos1011PriceS10A5L9Range689Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range689
