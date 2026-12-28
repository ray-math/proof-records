import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range882Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range882Table : List Erdos1011PriceWitness := [
  ⟨882, 2, 6, 4, 46⟩,
  ⟨882, 16, 6, 6, 46⟩,
  ⟨882, 18, 6, 6, 70⟩,
  ⟨882, 32, 6, 8, 44⟩,
  ⟨882, 34, 6, 8, 70⟩,
  ⟨882, 64, 6, 6, 46⟩,
  ⟨882, 66, 6, 6, 70⟩,
  ⟨882, 80, 6, 6, 72⟩,
  ⟨882, 82, 6, 6, 84⟩,
  ⟨882, 256, 6, 4, 44⟩,
  ⟨882, 258, 6, 4, 70⟩,
  ⟨882, 272, 6, 6, 70⟩,
  ⟨882, 274, 6, 6, 82⟩,
  ⟨882, 288, 6, 6, 70⟩,
  ⟨882, 290, 6, 8, 84⟩,
  ⟨882, 320, 6, 6, 70⟩,
  ⟨882, 322, 6, 6, 84⟩,
  ⟨882, 336, 6, 6, 86⟩,
  ⟨882, 338, 6, 8, 88⟩,
  ⟨882, 512, 6, 8, 44⟩,
  ⟨882, 514, 6, 8, 70⟩,
  ⟨882, 528, 6, 8, 70⟩,
  ⟨882, 530, 4, 8, 84⟩,
  ⟨882, 544, 4, 8, 68⟩,
  ⟨882, 546, 4, 8, 80⟩,
  ⟨882, 576, 6, 8, 70⟩,
  ⟨882, 578, 6, 8, 84⟩,
  ⟨882, 592, 4, 8, 84⟩,
  ⟨882, 594, 4, 8, 86⟩,
  ⟨882, 768, 6, 6, 70⟩,
  ⟨882, 770, 6, 8, 84⟩,
  ⟨882, 784, 6, 8, 84⟩,
  ⟨882, 786, 6, 8, 86⟩,
  ⟨882, 800, 4, 8, 80⟩,
  ⟨882, 802, 4, 8, 86⟩,
  ⟨882, 832, 6, 8, 84⟩,
  ⟨882, 834, 6, 8, 88⟩,
  ⟨882, 848, 4, 8, 90⟩,
  ⟨882, 850, 6, 8, 84⟩]

theorem erdos1011PriceS10A5L9Range882Keys : erdos1011PriceS10A5L9Range882Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range882Domain 882 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range882Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range882Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range882 {R J : Nat}
    (hR : 882 ≤ R ∧ R < 883) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range882Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range882Keys erdos1011PriceS10A5L9Range882Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range882
