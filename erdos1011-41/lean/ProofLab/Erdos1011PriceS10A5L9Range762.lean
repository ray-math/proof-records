import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range762Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range762Table : List Erdos1011PriceWitness := [
  ⟨762, 2, 6, 2, 40⟩,
  ⟨762, 8, 6, 4, 40⟩,
  ⟨762, 10, 4, 4, 68⟩,
  ⟨762, 16, 6, 6, 42⟩,
  ⟨762, 18, 4, 6, 66⟩,
  ⟨762, 32, 6, 6, 42⟩,
  ⟨762, 34, 4, 6, 66⟩,
  ⟨762, 40, 4, 6, 66⟩,
  ⟨762, 42, 4, 6, 82⟩,
  ⟨762, 64, 6, 6, 42⟩,
  ⟨762, 66, 4, 6, 66⟩,
  ⟨762, 72, 4, 6, 66⟩,
  ⟨762, 74, 4, 6, 82⟩,
  ⟨762, 80, 4, 6, 66⟩,
  ⟨762, 82, 4, 6, 82⟩,
  ⟨762, 128, 6, 4, 42⟩,
  ⟨762, 130, 4, 4, 66⟩,
  ⟨762, 136, 4, 4, 68⟩,
  ⟨762, 138, 4, 6, 82⟩,
  ⟨762, 144, 4, 6, 66⟩,
  ⟨762, 146, 4, 6, 80⟩,
  ⟨762, 160, 4, 6, 66⟩,
  ⟨762, 162, 4, 6, 80⟩,
  ⟨762, 168, 4, 6, 82⟩,
  ⟨762, 170, 4, 6, 92⟩,
  ⟨762, 512, 6, 6, 42⟩,
  ⟨762, 514, 4, 6, 66⟩,
  ⟨762, 520, 4, 6, 66⟩,
  ⟨762, 522, 4, 6, 82⟩,
  ⟨762, 528, 4, 6, 66⟩,
  ⟨762, 530, 4, 6, 82⟩,
  ⟨762, 544, 4, 6, 66⟩,
  ⟨762, 546, 4, 6, 82⟩,
  ⟨762, 552, 4, 8, 82⟩,
  ⟨762, 554, 4, 8, 92⟩,
  ⟨762, 576, 4, 6, 66⟩,
  ⟨762, 578, 4, 6, 82⟩,
  ⟨762, 584, 4, 8, 82⟩,
  ⟨762, 586, 4, 8, 92⟩,
  ⟨762, 592, 4, 8, 82⟩,
  ⟨762, 594, 3, 8, 92⟩,
  ⟨762, 640, 4, 6, 66⟩,
  ⟨762, 642, 4, 6, 80⟩,
  ⟨762, 648, 4, 6, 82⟩,
  ⟨762, 650, 4, 6, 92⟩,
  ⟨762, 656, 4, 8, 82⟩,
  ⟨762, 658, 3, 8, 90⟩,
  ⟨762, 672, 4, 8, 82⟩,
  ⟨762, 674, 4, 8, 90⟩,
  ⟨762, 680, 4, 8, 92⟩,
  ⟨762, 682, 4, 8, 96⟩]

theorem erdos1011PriceS10A5L9Range762Keys : erdos1011PriceS10A5L9Range762Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range762Domain 762 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range762Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range762Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range762 {R J : Nat}
    (hR : 762 ≤ R ∧ R < 763) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range762Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range762Keys erdos1011PriceS10A5L9Range762Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range762
