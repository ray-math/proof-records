import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range787Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range787Table : List Erdos1011PriceWitness := [
  ⟨787, 1, 6, 8, 38⟩,
  ⟨787, 2, 6, 6, 40⟩,
  ⟨787, 16, 8, 6, 38⟩,
  ⟨787, 17, 6, 8, 58⟩,
  ⟨787, 18, 6, 6, 58⟩,
  ⟨787, 256, 8, 6, 38⟩,
  ⟨787, 258, 6, 8, 60⟩,
  ⟨787, 272, 6, 6, 60⟩,
  ⟨787, 274, 6, 8, 68⟩,
  ⟨787, 512, 6, 8, 38⟩,
  ⟨787, 513, 6, 8, 54⟩,
  ⟨787, 514, 6, 8, 56⟩,
  ⟨787, 528, 6, 8, 58⟩,
  ⟨787, 529, 6, 8, 62⟩,
  ⟨787, 530, 6, 8, 64⟩,
  ⟨787, 768, 6, 8, 58⟩,
  ⟨787, 770, 6, 8, 64⟩,
  ⟨787, 784, 6, 8, 66⟩,
  ⟨787, 786, 6, 8, 60⟩,
  ⟨788, 4, 8, 6, 32⟩,
  ⟨788, 16, 8, 6, 30⟩,
  ⟨788, 20, 8, 8, 48⟩,
  ⟨788, 256, 8, 8, 32⟩,
  ⟨788, 260, 8, 8, 48⟩,
  ⟨788, 272, 8, 8, 48⟩,
  ⟨788, 276, 8, 8, 48⟩,
  ⟨788, 512, 6, 8, 32⟩,
  ⟨788, 516, 6, 8, 44⟩,
  ⟨788, 528, 6, 8, 46⟩,
  ⟨788, 532, 6, 8, 46⟩,
  ⟨788, 768, 6, 8, 42⟩,
  ⟨788, 772, 6, 8, 42⟩,
  ⟨788, 784, 6, 8, 44⟩,
  ⟨788, 788, 0, 8, 32⟩,
  ⟨789, 1, 8, 6, 40⟩,
  ⟨789, 4, 8, 4, 38⟩,
  ⟨789, 5, 8, 6, 64⟩,
  ⟨789, 16, 8, 6, 38⟩,
  ⟨789, 17, 8, 6, 62⟩,
  ⟨789, 20, 8, 6, 60⟩,
  ⟨789, 21, 8, 8, 72⟩,
  ⟨789, 256, 8, 8, 40⟩,
  ⟨789, 260, 6, 6, 64⟩,
  ⟨789, 272, 6, 8, 64⟩,
  ⟨789, 276, 6, 8, 72⟩,
  ⟨789, 512, 6, 8, 38⟩,
  ⟨789, 513, 6, 8, 56⟩,
  ⟨789, 516, 6, 8, 58⟩,
  ⟨789, 517, 6, 8, 64⟩,
  ⟨789, 528, 6, 8, 58⟩,
  ⟨789, 529, 6, 8, 64⟩,
  ⟨789, 532, 6, 8, 66⟩,
  ⟨789, 533, 6, 8, 60⟩,
  ⟨789, 768, 6, 8, 54⟩,
  ⟨789, 772, 6, 8, 62⟩,
  ⟨789, 784, 4, 8, 62⟩,
  ⟨789, 788, 6, 8, 58⟩,
  ⟨790, 2, 8, 6, 40⟩,
  ⟨790, 4, 8, 6, 40⟩,
  ⟨790, 16, 8, 6, 38⟩,
  ⟨790, 18, 6, 6, 62⟩,
  ⟨790, 20, 6, 8, 64⟩,
  ⟨790, 256, 8, 6, 38⟩,
  ⟨790, 258, 6, 8, 64⟩,
  ⟨790, 260, 6, 6, 62⟩,
  ⟨790, 272, 8, 6, 60⟩,
  ⟨790, 274, 6, 8, 72⟩,
  ⟨790, 276, 6, 8, 72⟩,
  ⟨790, 512, 6, 8, 36⟩,
  ⟨790, 514, 6, 8, 54⟩,
  ⟨790, 516, 6, 8, 54⟩,
  ⟨790, 528, 6, 8, 56⟩,
  ⟨790, 530, 6, 8, 62⟩,
  ⟨790, 532, 6, 8, 62⟩,
  ⟨790, 768, 6, 8, 56⟩,
  ⟨790, 770, 6, 8, 62⟩,
  ⟨790, 772, 6, 8, 62⟩,
  ⟨790, 784, 6, 8, 64⟩,
  ⟨790, 786, 6, 8, 58⟩,
  ⟨790, 788, 6, 8, 58⟩]

theorem erdos1011PriceS10A4L9Range787Keys : erdos1011PriceS10A4L9Range787Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range787Domain 787 4 := by decide +kernel

theorem erdos1011PriceS10A4L9Range787Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range787Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range787 {R J : Nat}
    (hR : 787 ≤ R ∧ R < 791) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range787Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range787Keys erdos1011PriceS10A4L9Range787Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range787
