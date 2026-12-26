import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range837Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range837Table : List Erdos1011PriceWitness := [
  ⟨837, 1, 8, 6, 42⟩,
  ⟨837, 4, 8, 6, 40⟩,
  ⟨837, 5, 8, 8, 66⟩,
  ⟨837, 64, 8, 6, 40⟩,
  ⟨837, 65, 8, 6, 64⟩,
  ⟨837, 68, 8, 6, 62⟩,
  ⟨837, 69, 8, 8, 74⟩,
  ⟨837, 256, 8, 6, 42⟩,
  ⟨837, 260, 8, 6, 64⟩,
  ⟨837, 320, 8, 8, 66⟩,
  ⟨837, 324, 8, 8, 74⟩,
  ⟨837, 512, 6, 8, 38⟩,
  ⟨837, 513, 6, 8, 58⟩,
  ⟨837, 516, 6, 8, 58⟩,
  ⟨837, 517, 6, 10, 68⟩,
  ⟨837, 576, 6, 8, 58⟩,
  ⟨837, 577, 6, 8, 66⟩,
  ⟨837, 580, 6, 8, 66⟩,
  ⟨837, 581, 6, 10, 66⟩,
  ⟨837, 768, 6, 8, 58⟩,
  ⟨837, 772, 6, 8, 66⟩,
  ⟨837, 832, 6, 10, 68⟩,
  ⟨837, 836, 6, 10, 66⟩,
  ⟨838, 2, 8, 6, 42⟩,
  ⟨838, 4, 8, 8, 42⟩,
  ⟨838, 64, 8, 6, 40⟩,
  ⟨838, 66, 8, 6, 64⟩,
  ⟨838, 68, 8, 8, 66⟩,
  ⟨838, 256, 8, 4, 40⟩,
  ⟨838, 258, 8, 6, 66⟩,
  ⟨838, 260, 8, 6, 66⟩,
  ⟨838, 320, 8, 6, 62⟩,
  ⟨838, 322, 8, 8, 74⟩,
  ⟨838, 324, 8, 8, 74⟩,
  ⟨838, 512, 6, 8, 40⟩,
  ⟨838, 514, 6, 8, 60⟩,
  ⟨838, 516, 6, 10, 58⟩,
  ⟨838, 576, 6, 8, 60⟩,
  ⟨838, 578, 6, 8, 68⟩,
  ⟨838, 580, 4, 10, 68⟩,
  ⟨838, 768, 6, 8, 60⟩,
  ⟨838, 770, 6, 8, 70⟩,
  ⟨838, 772, 6, 8, 68⟩,
  ⟨838, 832, 6, 8, 68⟩,
  ⟨838, 834, 6, 10, 68⟩,
  ⟨838, 836, 6, 10, 66⟩,
  ⟨839, 1, 6, 6, 42⟩,
  ⟨839, 2, 6, 6, 42⟩,
  ⟨839, 4, 6, 6, 42⟩,
  ⟨839, 5, 6, 8, 68⟩,
  ⟨839, 64, 6, 4, 40⟩,
  ⟨839, 65, 6, 6, 66⟩,
  ⟨839, 66, 6, 6, 66⟩,
  ⟨839, 68, 6, 6, 66⟩,
  ⟨839, 69, 6, 8, 82⟩,
  ⟨839, 256, 6, 4, 42⟩,
  ⟨839, 258, 6, 6, 68⟩,
  ⟨839, 260, 6, 6, 66⟩,
  ⟨839, 320, 6, 6, 66⟩,
  ⟨839, 322, 6, 8, 82⟩,
  ⟨839, 324, 6, 6, 80⟩,
  ⟨839, 512, 6, 6, 42⟩,
  ⟨839, 513, 4, 8, 68⟩,
  ⟨839, 514, 4, 8, 68⟩,
  ⟨839, 516, 6, 8, 68⟩,
  ⟨839, 517, 4, 8, 80⟩,
  ⟨839, 576, 6, 6, 66⟩,
  ⟨839, 577, 4, 8, 80⟩,
  ⟨839, 578, 4, 8, 80⟩,
  ⟨839, 580, 6, 8, 82⟩,
  ⟨839, 581, 4, 8, 86⟩,
  ⟨839, 768, 6, 6, 68⟩,
  ⟨839, 770, 4, 8, 80⟩,
  ⟨839, 772, 6, 8, 82⟩,
  ⟨839, 832, 6, 8, 82⟩,
  ⟨839, 834, 4, 8, 88⟩,
  ⟨839, 836, 6, 8, 86⟩]

theorem erdos1011PriceS10A5L9Range837Keys : erdos1011PriceS10A5L9Range837Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range837Domain 837 3 := by decide +kernel

theorem erdos1011PriceS10A5L9Range837Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range837Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range837 {R J : Nat}
    (hR : 837 ≤ R ∧ R < 840) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range837Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range837Keys erdos1011PriceS10A5L9Range837Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range837
