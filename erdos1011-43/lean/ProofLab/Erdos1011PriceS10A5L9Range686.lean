import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range686Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range686Table : List Erdos1011PriceWitness := [
  ⟨686, 2, 6, 6, 46⟩,
  ⟨686, 4, 6, 8, 44⟩,
  ⟨686, 8, 6, 6, 46⟩,
  ⟨686, 10, 6, 6, 72⟩,
  ⟨686, 32, 6, 4, 44⟩,
  ⟨686, 34, 6, 6, 70⟩,
  ⟨686, 36, 6, 6, 70⟩,
  ⟨686, 40, 6, 6, 70⟩,
  ⟨686, 42, 6, 6, 86⟩,
  ⟨686, 128, 6, 4, 46⟩,
  ⟨686, 130, 6, 6, 70⟩,
  ⟨686, 132, 6, 8, 70⟩,
  ⟨686, 136, 6, 6, 70⟩,
  ⟨686, 138, 6, 6, 84⟩,
  ⟨686, 160, 6, 4, 70⟩,
  ⟨686, 162, 6, 6, 82⟩,
  ⟨686, 164, 6, 8, 84⟩,
  ⟨686, 168, 6, 6, 84⟩,
  ⟨686, 170, 6, 8, 88⟩,
  ⟨686, 512, 6, 8, 44⟩,
  ⟨686, 514, 6, 8, 70⟩,
  ⟨686, 516, 4, 8, 68⟩,
  ⟨686, 520, 6, 8, 70⟩,
  ⟨686, 522, 4, 8, 84⟩,
  ⟨686, 544, 6, 6, 70⟩,
  ⟨686, 546, 6, 8, 84⟩,
  ⟨686, 548, 4, 8, 80⟩,
  ⟨686, 552, 6, 8, 84⟩,
  ⟨686, 554, 4, 8, 90⟩,
  ⟨686, 640, 6, 8, 70⟩,
  ⟨686, 642, 4, 8, 84⟩,
  ⟨686, 644, 4, 8, 80⟩,
  ⟨686, 648, 6, 8, 84⟩,
  ⟨686, 650, 4, 8, 86⟩,
  ⟨686, 672, 6, 8, 84⟩,
  ⟨686, 674, 6, 8, 86⟩,
  ⟨686, 676, 4, 8, 86⟩,
  ⟨686, 680, 6, 8, 88⟩,
  ⟨686, 682, 6, 8, 84⟩]

theorem erdos1011PriceS10A5L9Range686Keys : erdos1011PriceS10A5L9Range686Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range686Domain 686 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range686Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range686Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range686 {R J : Nat}
    (hR : 686 ≤ R ∧ R < 687) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range686Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range686Keys erdos1011PriceS10A5L9Range686Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range686
