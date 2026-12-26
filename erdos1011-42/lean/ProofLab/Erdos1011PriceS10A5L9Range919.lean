import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range919Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range919Table : List Erdos1011PriceWitness := [
  ⟨919, 1, 6, 6, 42⟩,
  ⟨919, 2, 6, 6, 42⟩,
  ⟨919, 4, 6, 4, 40⟩,
  ⟨919, 5, 4, 6, 66⟩,
  ⟨919, 16, 6, 2, 40⟩,
  ⟨919, 17, 4, 6, 66⟩,
  ⟨919, 18, 4, 6, 66⟩,
  ⟨919, 20, 4, 4, 68⟩,
  ⟨919, 21, 4, 6, 82⟩,
  ⟨919, 128, 6, 4, 42⟩,
  ⟨919, 129, 4, 6, 66⟩,
  ⟨919, 130, 4, 6, 66⟩,
  ⟨919, 132, 4, 4, 68⟩,
  ⟨919, 133, 4, 6, 82⟩,
  ⟨919, 144, 4, 4, 66⟩,
  ⟨919, 145, 4, 6, 80⟩,
  ⟨919, 146, 4, 6, 80⟩,
  ⟨919, 148, 4, 6, 82⟩,
  ⟨919, 149, 4, 6, 92⟩,
  ⟨919, 256, 6, 6, 42⟩,
  ⟨919, 258, 4, 6, 66⟩,
  ⟨919, 260, 4, 6, 66⟩,
  ⟨919, 272, 4, 6, 66⟩,
  ⟨919, 274, 4, 6, 82⟩,
  ⟨919, 276, 4, 6, 82⟩,
  ⟨919, 512, 6, 6, 42⟩,
  ⟨919, 513, 4, 6, 66⟩,
  ⟨919, 514, 4, 6, 66⟩,
  ⟨919, 516, 4, 6, 66⟩,
  ⟨919, 517, 4, 8, 82⟩,
  ⟨919, 528, 4, 6, 66⟩,
  ⟨919, 529, 4, 6, 82⟩,
  ⟨919, 530, 4, 6, 82⟩,
  ⟨919, 532, 4, 6, 82⟩,
  ⟨919, 533, 4, 8, 92⟩,
  ⟨919, 640, 4, 6, 66⟩,
  ⟨919, 641, 4, 8, 82⟩,
  ⟨919, 642, 4, 8, 82⟩,
  ⟨919, 644, 4, 6, 82⟩,
  ⟨919, 645, 4, 8, 92⟩,
  ⟨919, 656, 4, 6, 80⟩,
  ⟨919, 657, 4, 8, 90⟩,
  ⟨919, 658, 3, 8, 90⟩,
  ⟨919, 660, 4, 6, 92⟩,
  ⟨919, 661, 4, 8, 96⟩,
  ⟨919, 768, 4, 6, 66⟩,
  ⟨919, 770, 4, 8, 82⟩,
  ⟨919, 772, 4, 8, 82⟩,
  ⟨919, 784, 4, 6, 82⟩,
  ⟨919, 786, 3, 8, 92⟩,
  ⟨919, 788, 4, 8, 92⟩,
  ⟨920, 8, 6, 6, 38⟩,
  ⟨920, 16, 6, 6, 38⟩,
  ⟨920, 128, 6, 6, 38⟩,
  ⟨920, 136, 6, 8, 58⟩,
  ⟨920, 144, 6, 8, 56⟩,
  ⟨920, 256, 6, 6, 38⟩,
  ⟨920, 264, 6, 6, 60⟩,
  ⟨920, 272, 6, 8, 58⟩,
  ⟨920, 512, 6, 8, 36⟩,
  ⟨920, 520, 6, 8, 56⟩,
  ⟨920, 528, 6, 8, 56⟩,
  ⟨920, 640, 6, 8, 56⟩,
  ⟨920, 648, 6, 8, 68⟩,
  ⟨920, 656, 6, 8, 66⟩,
  ⟨920, 768, 6, 8, 56⟩,
  ⟨920, 776, 6, 8, 68⟩,
  ⟨920, 784, 6, 8, 68⟩]

theorem erdos1011PriceS10A5L9Range919Keys : erdos1011PriceS10A5L9Range919Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range919Domain 919 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range919Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range919Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range919 {R J : Nat}
    (hR : 919 ≤ R ∧ R < 921) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range919Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range919Keys erdos1011PriceS10A5L9Range919Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range919
