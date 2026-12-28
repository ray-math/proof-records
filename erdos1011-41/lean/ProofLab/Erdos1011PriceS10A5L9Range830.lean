import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range830Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range830Table : List Erdos1011PriceWitness := [
  ⟨830, 2, 6, 4, 40⟩,
  ⟨830, 4, 6, 6, 42⟩,
  ⟨830, 8, 6, 6, 42⟩,
  ⟨830, 10, 4, 6, 66⟩,
  ⟨830, 16, 6, 6, 42⟩,
  ⟨830, 18, 4, 6, 66⟩,
  ⟨830, 20, 4, 6, 66⟩,
  ⟨830, 32, 6, 4, 42⟩,
  ⟨830, 34, 4, 4, 68⟩,
  ⟨830, 36, 4, 6, 66⟩,
  ⟨830, 40, 4, 6, 66⟩,
  ⟨830, 42, 4, 6, 82⟩,
  ⟨830, 256, 6, 2, 40⟩,
  ⟨830, 258, 4, 4, 68⟩,
  ⟨830, 260, 4, 6, 66⟩,
  ⟨830, 264, 4, 6, 66⟩,
  ⟨830, 266, 4, 6, 82⟩,
  ⟨830, 272, 4, 6, 66⟩,
  ⟨830, 274, 4, 6, 82⟩,
  ⟨830, 276, 4, 6, 82⟩,
  ⟨830, 288, 4, 4, 66⟩,
  ⟨830, 290, 4, 6, 82⟩,
  ⟨830, 292, 4, 6, 80⟩,
  ⟨830, 296, 4, 6, 80⟩,
  ⟨830, 298, 4, 6, 92⟩,
  ⟨830, 512, 6, 6, 42⟩,
  ⟨830, 514, 4, 6, 66⟩,
  ⟨830, 516, 4, 6, 66⟩,
  ⟨830, 520, 4, 6, 66⟩,
  ⟨830, 522, 4, 8, 82⟩,
  ⟨830, 528, 4, 6, 66⟩,
  ⟨830, 530, 4, 8, 82⟩,
  ⟨830, 532, 4, 8, 82⟩,
  ⟨830, 544, 4, 6, 66⟩,
  ⟨830, 546, 4, 6, 82⟩,
  ⟨830, 548, 4, 8, 82⟩,
  ⟨830, 552, 4, 8, 82⟩,
  ⟨830, 554, 4, 8, 92⟩,
  ⟨830, 768, 4, 6, 66⟩,
  ⟨830, 770, 4, 6, 82⟩,
  ⟨830, 772, 4, 6, 82⟩,
  ⟨830, 776, 4, 6, 82⟩,
  ⟨830, 778, 4, 8, 92⟩,
  ⟨830, 784, 4, 6, 82⟩,
  ⟨830, 786, 4, 8, 92⟩,
  ⟨830, 788, 3, 8, 92⟩,
  ⟨830, 800, 4, 6, 80⟩,
  ⟨830, 802, 4, 6, 92⟩,
  ⟨830, 804, 3, 8, 90⟩,
  ⟨830, 808, 4, 8, 90⟩,
  ⟨830, 810, 4, 8, 96⟩]

theorem erdos1011PriceS10A5L9Range830Keys : erdos1011PriceS10A5L9Range830Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range830Domain 830 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range830Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range830Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range830 {R J : Nat}
    (hR : 830 ≤ R ∧ R < 831) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range830Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range830Keys erdos1011PriceS10A5L9Range830Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range830
