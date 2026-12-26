import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range702Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range702Table : List Erdos1011PriceWitness := [
  ⟨702, 2, 6, 4, 42⟩,
  ⟨702, 4, 6, 6, 42⟩,
  ⟨702, 8, 6, 6, 42⟩,
  ⟨702, 10, 4, 6, 66⟩,
  ⟨702, 16, 6, 6, 42⟩,
  ⟨702, 18, 4, 6, 66⟩,
  ⟨702, 20, 4, 6, 66⟩,
  ⟨702, 32, 6, 4, 40⟩,
  ⟨702, 34, 4, 4, 68⟩,
  ⟨702, 36, 4, 6, 66⟩,
  ⟨702, 40, 4, 6, 66⟩,
  ⟨702, 42, 4, 6, 82⟩,
  ⟨702, 128, 6, 2, 40⟩,
  ⟨702, 130, 4, 4, 66⟩,
  ⟨702, 132, 4, 6, 66⟩,
  ⟨702, 136, 4, 6, 66⟩,
  ⟨702, 138, 4, 6, 80⟩,
  ⟨702, 144, 4, 6, 66⟩,
  ⟨702, 146, 4, 6, 80⟩,
  ⟨702, 148, 4, 6, 82⟩,
  ⟨702, 160, 4, 4, 68⟩,
  ⟨702, 162, 4, 6, 82⟩,
  ⟨702, 164, 4, 6, 82⟩,
  ⟨702, 168, 4, 6, 82⟩,
  ⟨702, 170, 4, 6, 92⟩,
  ⟨702, 512, 6, 6, 42⟩,
  ⟨702, 514, 4, 6, 66⟩,
  ⟨702, 516, 4, 6, 66⟩,
  ⟨702, 520, 4, 6, 66⟩,
  ⟨702, 522, 4, 8, 82⟩,
  ⟨702, 528, 4, 6, 66⟩,
  ⟨702, 530, 4, 8, 82⟩,
  ⟨702, 532, 4, 8, 82⟩,
  ⟨702, 544, 4, 6, 66⟩,
  ⟨702, 546, 4, 6, 82⟩,
  ⟨702, 548, 4, 8, 82⟩,
  ⟨702, 552, 4, 8, 82⟩,
  ⟨702, 554, 4, 8, 92⟩,
  ⟨702, 640, 4, 6, 66⟩,
  ⟨702, 642, 4, 6, 80⟩,
  ⟨702, 644, 4, 6, 82⟩,
  ⟨702, 648, 4, 6, 82⟩,
  ⟨702, 650, 4, 8, 90⟩,
  ⟨702, 656, 4, 6, 82⟩,
  ⟨702, 658, 3, 8, 90⟩,
  ⟨702, 660, 3, 8, 92⟩,
  ⟨702, 672, 4, 6, 82⟩,
  ⟨702, 674, 4, 6, 92⟩,
  ⟨702, 676, 4, 8, 92⟩,
  ⟨702, 680, 4, 8, 92⟩,
  ⟨702, 682, 4, 8, 96⟩]

theorem erdos1011PriceS10A5L9Range702Keys : erdos1011PriceS10A5L9Range702Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range702Domain 702 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range702Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range702Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range702 {R J : Nat}
    (hR : 702 ≤ R ∧ R < 703) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range702Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range702Keys erdos1011PriceS10A5L9Range702Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range702
