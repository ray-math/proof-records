import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range633Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range633Table : List Erdos1011PriceWitness := [
  ⟨633, 1, 6, 4, 36⟩,
  ⟨633, 8, 6, 6, 36⟩,
  ⟨633, 9, 6, 6, 60⟩,
  ⟨633, 16, 6, 6, 36⟩,
  ⟨633, 17, 6, 6, 62⟩,
  ⟨633, 32, 6, 6, 36⟩,
  ⟨633, 33, 6, 6, 62⟩,
  ⟨633, 40, 6, 6, 64⟩,
  ⟨633, 41, 6, 8, 78⟩,
  ⟨633, 64, 6, 6, 36⟩,
  ⟨633, 65, 6, 6, 60⟩,
  ⟨633, 72, 6, 6, 62⟩,
  ⟨633, 73, 6, 6, 74⟩,
  ⟨633, 80, 6, 6, 64⟩,
  ⟨633, 81, 6, 8, 78⟩,
  ⟨633, 512, 6, 6, 36⟩,
  ⟨633, 513, 6, 6, 62⟩,
  ⟨633, 520, 6, 6, 64⟩,
  ⟨633, 521, 6, 8, 78⟩,
  ⟨633, 528, 6, 8, 64⟩,
  ⟨633, 529, 4, 8, 78⟩,
  ⟨633, 544, 6, 8, 64⟩,
  ⟨633, 545, 4, 8, 78⟩,
  ⟨633, 552, 4, 8, 78⟩,
  ⟨633, 553, 4, 8, 84⟩,
  ⟨633, 576, 6, 6, 64⟩,
  ⟨633, 577, 6, 8, 78⟩,
  ⟨633, 584, 4, 8, 80⟩,
  ⟨633, 585, 4, 8, 82⟩,
  ⟨633, 592, 4, 8, 78⟩,
  ⟨633, 593, 4, 8, 84⟩,
  ⟨634, 2, 6, 4, 40⟩,
  ⟨634, 8, 6, 4, 42⟩,
  ⟨634, 10, 6, 6, 66⟩,
  ⟨634, 16, 6, 6, 42⟩,
  ⟨634, 18, 6, 6, 66⟩,
  ⟨634, 32, 6, 6, 42⟩,
  ⟨634, 34, 6, 6, 66⟩,
  ⟨634, 40, 6, 6, 68⟩,
  ⟨634, 42, 6, 8, 82⟩,
  ⟨634, 64, 6, 6, 42⟩,
  ⟨634, 66, 6, 6, 66⟩,
  ⟨634, 72, 6, 6, 66⟩,
  ⟨634, 74, 6, 6, 80⟩,
  ⟨634, 80, 6, 8, 68⟩,
  ⟨634, 82, 6, 8, 82⟩,
  ⟨634, 512, 6, 6, 42⟩,
  ⟨634, 514, 6, 6, 66⟩,
  ⟨634, 520, 6, 6, 68⟩,
  ⟨634, 522, 6, 8, 82⟩,
  ⟨634, 528, 4, 8, 68⟩,
  ⟨634, 530, 4, 8, 80⟩,
  ⟨634, 544, 4, 8, 68⟩,
  ⟨634, 546, 4, 8, 80⟩,
  ⟨634, 552, 4, 8, 80⟩,
  ⟨634, 554, 4, 8, 88⟩,
  ⟨634, 576, 6, 8, 68⟩,
  ⟨634, 578, 6, 8, 82⟩,
  ⟨634, 584, 6, 8, 82⟩,
  ⟨634, 586, 6, 8, 86⟩,
  ⟨634, 592, 4, 8, 80⟩,
  ⟨634, 594, 4, 8, 86⟩]

theorem erdos1011PriceS10A5L9Range633Keys : erdos1011PriceS10A5L9Range633Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range633Domain 633 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range633Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range633Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range633 {R J : Nat}
    (hR : 633 ≤ R ∧ R < 635) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range633Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range633Keys erdos1011PriceS10A5L9Range633Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range633
