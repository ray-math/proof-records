import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range721Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range721Table : List Erdos1011PriceWitness := [
  ⟨721, 1, 8, 6, 40⟩,
  ⟨721, 16, 8, 6, 40⟩,
  ⟨721, 17, 8, 6, 62⟩,
  ⟨721, 64, 8, 6, 42⟩,
  ⟨721, 65, 8, 6, 64⟩,
  ⟨721, 80, 8, 8, 66⟩,
  ⟨721, 81, 8, 8, 74⟩,
  ⟨721, 128, 8, 6, 42⟩,
  ⟨721, 129, 8, 8, 66⟩,
  ⟨721, 144, 8, 6, 64⟩,
  ⟨721, 145, 8, 8, 74⟩,
  ⟨721, 512, 6, 8, 38⟩,
  ⟨721, 513, 6, 8, 58⟩,
  ⟨721, 528, 6, 8, 58⟩,
  ⟨721, 529, 6, 8, 66⟩,
  ⟨721, 576, 6, 8, 58⟩,
  ⟨721, 577, 6, 8, 66⟩,
  ⟨721, 592, 6, 10, 68⟩,
  ⟨721, 593, 6, 10, 66⟩,
  ⟨721, 640, 6, 8, 58⟩,
  ⟨721, 641, 6, 10, 68⟩,
  ⟨721, 656, 6, 8, 66⟩,
  ⟨721, 657, 6, 10, 66⟩,
  ⟨722, 2, 8, 6, 40⟩,
  ⟨722, 16, 8, 6, 38⟩,
  ⟨722, 18, 6, 6, 62⟩,
  ⟨722, 64, 8, 6, 38⟩,
  ⟨722, 66, 6, 6, 64⟩,
  ⟨722, 80, 8, 6, 64⟩,
  ⟨722, 82, 6, 8, 72⟩,
  ⟨722, 128, 8, 8, 40⟩,
  ⟨722, 130, 6, 8, 60⟩,
  ⟨722, 144, 6, 8, 62⟩,
  ⟨722, 146, 6, 8, 68⟩,
  ⟨722, 512, 6, 8, 38⟩,
  ⟨722, 514, 6, 8, 58⟩,
  ⟨722, 528, 6, 8, 58⟩,
  ⟨722, 530, 6, 8, 66⟩,
  ⟨722, 576, 6, 8, 58⟩,
  ⟨722, 578, 6, 8, 68⟩,
  ⟨722, 592, 6, 8, 70⟩,
  ⟨722, 594, 6, 10, 68⟩,
  ⟨722, 640, 6, 8, 58⟩,
  ⟨722, 642, 4, 10, 66⟩,
  ⟨722, 656, 6, 8, 68⟩,
  ⟨722, 658, 4, 10, 64⟩]

theorem erdos1011PriceS10A5L9Range721Keys : erdos1011PriceS10A5L9Range721Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range721Domain 721 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range721Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range721Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range721 {R J : Nat}
    (hR : 721 ≤ R ∧ R < 723) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range721Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range721Keys erdos1011PriceS10A5L9Range721Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range721
