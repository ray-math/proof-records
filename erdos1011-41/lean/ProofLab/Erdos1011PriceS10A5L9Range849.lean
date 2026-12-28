import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range849Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range849Table : List Erdos1011PriceWitness := [
  ⟨849, 1, 8, 8, 42⟩,
  ⟨849, 16, 8, 6, 40⟩,
  ⟨849, 17, 8, 8, 66⟩,
  ⟨849, 64, 8, 4, 40⟩,
  ⟨849, 65, 8, 6, 66⟩,
  ⟨849, 80, 8, 6, 62⟩,
  ⟨849, 81, 8, 8, 74⟩,
  ⟨849, 256, 8, 6, 42⟩,
  ⟨849, 272, 8, 6, 64⟩,
  ⟨849, 320, 8, 6, 66⟩,
  ⟨849, 336, 8, 8, 74⟩,
  ⟨849, 512, 6, 8, 40⟩,
  ⟨849, 513, 6, 10, 58⟩,
  ⟨849, 528, 6, 8, 60⟩,
  ⟨849, 529, 4, 10, 68⟩,
  ⟨849, 576, 6, 8, 60⟩,
  ⟨849, 577, 6, 8, 68⟩,
  ⟨849, 592, 6, 8, 68⟩,
  ⟨849, 593, 6, 10, 66⟩,
  ⟨849, 768, 6, 8, 60⟩,
  ⟨849, 784, 6, 8, 68⟩,
  ⟨849, 832, 6, 8, 70⟩,
  ⟨849, 848, 6, 10, 68⟩,
  ⟨850, 2, 8, 6, 44⟩,
  ⟨850, 16, 8, 6, 44⟩,
  ⟨850, 18, 8, 6, 68⟩,
  ⟨850, 64, 8, 6, 42⟩,
  ⟨850, 66, 8, 6, 66⟩,
  ⟨850, 80, 8, 6, 68⟩,
  ⟨850, 82, 8, 6, 76⟩,
  ⟨850, 256, 8, 6, 42⟩,
  ⟨850, 258, 8, 6, 68⟩,
  ⟨850, 272, 8, 6, 66⟩,
  ⟨850, 274, 8, 6, 76⟩,
  ⟨850, 320, 8, 6, 64⟩,
  ⟨850, 322, 8, 6, 76⟩,
  ⟨850, 336, 8, 6, 76⟩,
  ⟨850, 338, 8, 8, 68⟩,
  ⟨850, 512, 6, 10, 38⟩,
  ⟨850, 514, 6, 10, 58⟩,
  ⟨850, 528, 6, 10, 58⟩,
  ⟨850, 530, 4, 10, 62⟩,
  ⟨850, 576, 6, 8, 60⟩,
  ⟨850, 578, 4, 8, 68⟩,
  ⟨850, 592, 4, 10, 68⟩,
  ⟨850, 594, 4, 10, 60⟩,
  ⟨850, 768, 6, 8, 60⟩,
  ⟨850, 770, 4, 10, 68⟩,
  ⟨850, 784, 4, 8, 68⟩,
  ⟨850, 786, 4, 10, 60⟩,
  ⟨850, 832, 6, 8, 68⟩,
  ⟨850, 834, 4, 10, 66⟩,
  ⟨850, 848, 4, 10, 66⟩,
  ⟨850, 850, 0, 10, 50⟩]

theorem erdos1011PriceS10A5L9Range849Keys : erdos1011PriceS10A5L9Range849Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range849Domain 849 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range849Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range849Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range849 {R J : Nat}
    (hR : 849 ≤ R ∧ R < 851) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range849Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range849Keys erdos1011PriceS10A5L9Range849Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range849
