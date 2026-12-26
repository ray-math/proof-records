import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range746Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range746Table : List Erdos1011PriceWitness := [
  ⟨746, 2, 6, 4, 46⟩,
  ⟨746, 8, 6, 4, 44⟩,
  ⟨746, 10, 6, 4, 70⟩,
  ⟨746, 32, 6, 6, 46⟩,
  ⟨746, 34, 6, 6, 70⟩,
  ⟨746, 40, 6, 6, 70⟩,
  ⟨746, 42, 6, 6, 84⟩,
  ⟨746, 64, 6, 8, 44⟩,
  ⟨746, 66, 6, 8, 70⟩,
  ⟨746, 72, 6, 6, 70⟩,
  ⟨746, 74, 6, 8, 84⟩,
  ⟨746, 128, 6, 6, 46⟩,
  ⟨746, 130, 6, 6, 70⟩,
  ⟨746, 136, 6, 6, 70⟩,
  ⟨746, 138, 6, 6, 82⟩,
  ⟨746, 160, 6, 6, 72⟩,
  ⟨746, 162, 6, 6, 84⟩,
  ⟨746, 168, 6, 6, 86⟩,
  ⟨746, 170, 6, 8, 88⟩,
  ⟨746, 512, 6, 8, 44⟩,
  ⟨746, 514, 6, 8, 70⟩,
  ⟨746, 520, 6, 6, 70⟩,
  ⟨746, 522, 6, 8, 84⟩,
  ⟨746, 544, 6, 8, 70⟩,
  ⟨746, 546, 6, 8, 84⟩,
  ⟨746, 552, 6, 8, 84⟩,
  ⟨746, 554, 6, 8, 88⟩,
  ⟨746, 576, 4, 8, 68⟩,
  ⟨746, 578, 4, 8, 80⟩,
  ⟨746, 584, 4, 8, 80⟩,
  ⟨746, 586, 4, 8, 86⟩,
  ⟨746, 640, 6, 8, 70⟩,
  ⟨746, 642, 4, 8, 84⟩,
  ⟨746, 648, 6, 8, 84⟩,
  ⟨746, 650, 6, 8, 86⟩,
  ⟨746, 672, 4, 8, 84⟩,
  ⟨746, 674, 4, 8, 86⟩,
  ⟨746, 680, 4, 8, 90⟩,
  ⟨746, 682, 6, 8, 84⟩]

theorem erdos1011PriceS10A5L9Range746Keys : erdos1011PriceS10A5L9Range746Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range746Domain 746 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range746Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range746Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range746 {R J : Nat}
    (hR : 746 ≤ R ∧ R < 747) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range746Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range746Keys erdos1011PriceS10A5L9Range746Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range746
