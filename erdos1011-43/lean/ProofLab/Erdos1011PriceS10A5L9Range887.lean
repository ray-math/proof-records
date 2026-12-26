import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range887Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range887Table : List Erdos1011PriceWitness := [
  ⟨887, 1, 4, 4, 40⟩,
  ⟨887, 2, 4, 4, 40⟩,
  ⟨887, 4, 4, 2, 40⟩,
  ⟨887, 5, 4, 4, 66⟩,
  ⟨887, 16, 4, 2, 40⟩,
  ⟨887, 17, 4, 4, 66⟩,
  ⟨887, 18, 4, 4, 66⟩,
  ⟨887, 20, 4, 4, 66⟩,
  ⟨887, 21, 4, 6, 86⟩,
  ⟨887, 32, 4, 4, 40⟩,
  ⟨887, 33, 4, 6, 66⟩,
  ⟨887, 34, 4, 6, 66⟩,
  ⟨887, 36, 4, 4, 66⟩,
  ⟨887, 37, 3, 7, 83⟩,
  ⟨887, 64, 4, 2, 40⟩,
  ⟨887, 65, 4, 4, 66⟩,
  ⟨887, 66, 4, 4, 66⟩,
  ⟨887, 68, 4, 4, 64⟩,
  ⟨887, 69, 4, 6, 84⟩,
  ⟨887, 80, 4, 4, 64⟩,
  ⟨887, 81, 4, 6, 84⟩,
  ⟨887, 82, 4, 6, 84⟩,
  ⟨887, 84, 4, 4, 84⟩,
  ⟨887, 85, 4, 6, 98⟩,
  ⟨887, 256, 4, 2, 40⟩,
  ⟨887, 258, 4, 4, 66⟩,
  ⟨887, 260, 4, 4, 64⟩,
  ⟨887, 272, 4, 4, 64⟩,
  ⟨887, 274, 4, 6, 84⟩,
  ⟨887, 276, 4, 4, 84⟩,
  ⟨887, 288, 4, 4, 66⟩,
  ⟨887, 290, 3, 7, 83⟩,
  ⟨887, 292, 3, 6, 84⟩,
  ⟨887, 320, 4, 4, 66⟩,
  ⟨887, 322, 4, 6, 86⟩,
  ⟨887, 324, 4, 4, 84⟩,
  ⟨887, 336, 4, 4, 84⟩,
  ⟨887, 338, 4, 6, 98⟩,
  ⟨887, 340, 4, 6, 98⟩,
  ⟨887, 512, 4, 4, 40⟩,
  ⟨887, 513, 4, 6, 66⟩,
  ⟨887, 514, 4, 6, 66⟩,
  ⟨887, 516, 4, 4, 66⟩,
  ⟨887, 517, 3, 7, 83⟩,
  ⟨887, 528, 4, 4, 66⟩,
  ⟨887, 529, 3, 7, 83⟩,
  ⟨887, 530, 3, 6, 83⟩,
  ⟨887, 532, 4, 6, 86⟩,
  ⟨887, 533, 3, 8, 96⟩,
  ⟨887, 544, 3, 7, 65⟩,
  ⟨887, 545, 3, 8, 80⟩,
  ⟨887, 546, 3, 8, 80⟩,
  ⟨887, 548, 3, 7, 81⟩,
  ⟨887, 549, 2, 8, 92⟩,
  ⟨887, 576, 4, 4, 66⟩,
  ⟨887, 577, 3, 6, 83⟩,
  ⟨887, 578, 3, 7, 83⟩,
  ⟨887, 580, 3, 6, 84⟩,
  ⟨887, 581, 3, 7, 94⟩,
  ⟨887, 592, 3, 6, 84⟩,
  ⟨887, 593, 3, 7, 94⟩,
  ⟨887, 594, 3, 7, 94⟩,
  ⟨887, 596, 3, 7, 98⟩,
  ⟨887, 597, 3, 8, 102⟩,
  ⟨887, 768, 4, 4, 66⟩,
  ⟨887, 770, 3, 7, 83⟩,
  ⟨887, 772, 3, 6, 84⟩,
  ⟨887, 784, 3, 6, 84⟩,
  ⟨887, 786, 3, 7, 94⟩,
  ⟨887, 788, 3, 6, 98⟩,
  ⟨887, 800, 3, 7, 81⟩,
  ⟨887, 802, 2, 8, 92⟩,
  ⟨887, 804, 2, 8, 92⟩,
  ⟨887, 832, 4, 6, 86⟩,
  ⟨887, 834, 3, 8, 96⟩,
  ⟨887, 836, 3, 6, 98⟩,
  ⟨887, 848, 3, 7, 98⟩,
  ⟨887, 850, 3, 8, 102⟩,
  ⟨887, 852, 3, 8, 106⟩]

theorem erdos1011PriceS10A5L9Range887Keys : erdos1011PriceS10A5L9Range887Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range887Domain 887 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range887Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range887Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range887 {R J : Nat}
    (hR : 887 ≤ R ∧ R < 888) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range887Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range887Keys erdos1011PriceS10A5L9Range887Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range887
