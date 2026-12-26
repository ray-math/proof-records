import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range615Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range615Table : List Erdos1011PriceWitness := [
  ⟨615, 1, 6, 6, 36⟩,
  ⟨615, 2, 6, 6, 36⟩,
  ⟨615, 4, 6, 6, 36⟩,
  ⟨615, 5, 6, 6, 62⟩,
  ⟨615, 32, 6, 6, 36⟩,
  ⟨615, 33, 6, 6, 62⟩,
  ⟨615, 34, 6, 6, 64⟩,
  ⟨615, 36, 6, 6, 60⟩,
  ⟨615, 37, 6, 6, 78⟩,
  ⟨615, 64, 6, 6, 36⟩,
  ⟨615, 65, 6, 6, 60⟩,
  ⟨615, 66, 6, 6, 64⟩,
  ⟨615, 68, 6, 6, 62⟩,
  ⟨615, 69, 6, 6, 78⟩,
  ⟨615, 512, 6, 6, 36⟩,
  ⟨615, 513, 6, 6, 64⟩,
  ⟨615, 514, 4, 8, 64⟩,
  ⟨615, 516, 6, 6, 64⟩,
  ⟨615, 517, 4, 8, 78⟩,
  ⟨615, 544, 6, 6, 64⟩,
  ⟨615, 545, 4, 8, 78⟩,
  ⟨615, 546, 4, 8, 76⟩,
  ⟨615, 548, 4, 8, 76⟩,
  ⟨615, 549, 4, 8, 82⟩,
  ⟨615, 576, 6, 6, 64⟩,
  ⟨615, 577, 4, 8, 76⟩,
  ⟨615, 578, 4, 8, 76⟩,
  ⟨615, 580, 4, 8, 78⟩,
  ⟨615, 581, 4, 8, 82⟩,
  ⟨616, 8, 8, 6, 32⟩,
  ⟨616, 32, 8, 6, 34⟩,
  ⟨616, 40, 8, 8, 50⟩,
  ⟨616, 64, 8, 8, 34⟩,
  ⟨616, 72, 8, 8, 50⟩,
  ⟨616, 512, 8, 8, 34⟩,
  ⟨616, 520, 6, 8, 50⟩,
  ⟨616, 544, 6, 8, 50⟩,
  ⟨616, 552, 6, 10, 54⟩,
  ⟨616, 576, 6, 10, 46⟩,
  ⟨616, 584, 6, 10, 50⟩,
  ⟨617, 1, 8, 6, 40⟩,
  ⟨617, 8, 8, 6, 38⟩,
  ⟨617, 9, 6, 6, 62⟩,
  ⟨617, 32, 8, 6, 38⟩,
  ⟨617, 33, 6, 6, 64⟩,
  ⟨617, 40, 8, 6, 64⟩,
  ⟨617, 41, 6, 8, 72⟩,
  ⟨617, 64, 8, 8, 40⟩,
  ⟨617, 65, 6, 8, 60⟩,
  ⟨617, 72, 6, 8, 62⟩,
  ⟨617, 73, 6, 8, 68⟩,
  ⟨617, 512, 6, 8, 38⟩,
  ⟨617, 513, 6, 8, 58⟩,
  ⟨617, 520, 6, 8, 58⟩,
  ⟨617, 521, 6, 8, 66⟩,
  ⟨617, 544, 6, 8, 58⟩,
  ⟨617, 545, 6, 8, 68⟩,
  ⟨617, 552, 6, 8, 70⟩,
  ⟨617, 553, 6, 10, 68⟩,
  ⟨617, 576, 6, 8, 58⟩,
  ⟨617, 577, 4, 10, 66⟩,
  ⟨617, 584, 6, 8, 68⟩,
  ⟨617, 585, 4, 10, 64⟩]

theorem erdos1011PriceS10A5L9Range615Keys : erdos1011PriceS10A5L9Range615Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range615Domain 615 3 := by decide +kernel

theorem erdos1011PriceS10A5L9Range615Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range615Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range615 {R J : Nat}
    (hR : 615 ≤ R ∧ R < 618) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range615Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range615Keys erdos1011PriceS10A5L9Range615Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range615
