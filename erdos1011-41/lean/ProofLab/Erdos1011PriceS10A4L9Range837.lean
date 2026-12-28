import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range837Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range837Table : List Erdos1011PriceWitness := [
  ⟨837, 1, 8, 6, 40⟩,
  ⟨837, 4, 8, 6, 38⟩,
  ⟨837, 5, 6, 8, 64⟩,
  ⟨837, 64, 8, 6, 38⟩,
  ⟨837, 65, 6, 6, 62⟩,
  ⟨837, 68, 8, 6, 60⟩,
  ⟨837, 69, 6, 8, 72⟩,
  ⟨837, 256, 8, 6, 40⟩,
  ⟨837, 260, 6, 6, 62⟩,
  ⟨837, 320, 6, 8, 64⟩,
  ⟨837, 324, 6, 8, 72⟩,
  ⟨837, 512, 6, 8, 36⟩,
  ⟨837, 513, 6, 8, 54⟩,
  ⟨837, 516, 6, 8, 56⟩,
  ⟨837, 517, 6, 8, 62⟩,
  ⟨837, 576, 6, 8, 56⟩,
  ⟨837, 577, 6, 8, 62⟩,
  ⟨837, 580, 6, 8, 64⟩,
  ⟨837, 581, 6, 8, 58⟩,
  ⟨837, 768, 6, 8, 54⟩,
  ⟨837, 772, 6, 8, 62⟩,
  ⟨837, 832, 6, 8, 62⟩,
  ⟨837, 836, 6, 8, 58⟩,
  ⟨838, 2, 8, 6, 40⟩,
  ⟨838, 4, 8, 8, 40⟩,
  ⟨838, 64, 8, 6, 38⟩,
  ⟨838, 66, 8, 6, 62⟩,
  ⟨838, 68, 6, 8, 64⟩,
  ⟨838, 256, 8, 4, 38⟩,
  ⟨838, 258, 8, 6, 64⟩,
  ⟨838, 260, 6, 6, 64⟩,
  ⟨838, 320, 8, 6, 60⟩,
  ⟨838, 322, 8, 8, 72⟩,
  ⟨838, 324, 6, 8, 72⟩,
  ⟨838, 512, 6, 8, 38⟩,
  ⟨838, 514, 6, 8, 56⟩,
  ⟨838, 516, 6, 8, 54⟩,
  ⟨838, 576, 6, 8, 58⟩,
  ⟨838, 578, 6, 8, 64⟩,
  ⟨838, 580, 4, 8, 62⟩,
  ⟨838, 768, 6, 8, 58⟩,
  ⟨838, 770, 6, 8, 64⟩,
  ⟨838, 772, 6, 8, 62⟩,
  ⟨838, 832, 6, 8, 66⟩,
  ⟨838, 834, 6, 8, 60⟩,
  ⟨838, 836, 6, 8, 58⟩,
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
  ⟨839, 513, 4, 8, 66⟩,
  ⟨839, 514, 4, 8, 66⟩,
  ⟨839, 516, 6, 8, 68⟩,
  ⟨839, 517, 4, 8, 74⟩,
  ⟨839, 576, 6, 6, 66⟩,
  ⟨839, 577, 4, 8, 78⟩,
  ⟨839, 578, 4, 8, 78⟩,
  ⟨839, 580, 6, 8, 82⟩,
  ⟨839, 581, 4, 8, 78⟩,
  ⟨839, 768, 6, 6, 68⟩,
  ⟨839, 770, 4, 8, 76⟩,
  ⟨839, 772, 6, 8, 82⟩,
  ⟨839, 832, 6, 8, 82⟩,
  ⟨839, 834, 4, 8, 80⟩,
  ⟨839, 836, 6, 8, 84⟩]

theorem erdos1011PriceS10A4L9Range837Keys : erdos1011PriceS10A4L9Range837Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range837Domain 837 3 := by decide +kernel

theorem erdos1011PriceS10A4L9Range837Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range837Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range837 {R J : Nat}
    (hR : 837 ≤ R ∧ R < 840) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range837Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range837Keys erdos1011PriceS10A4L9Range837Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range837
