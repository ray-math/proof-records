import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range837Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range837Table : List Erdos1011PriceWitness := [
  ⟨837, 1, 8, 6, 40⟩,
  ⟨837, 4, 8, 6, 38⟩,
  ⟨837, 5, 8, 8, 64⟩,
  ⟨837, 64, 8, 8, 40⟩,
  ⟨837, 68, 8, 8, 64⟩,
  ⟨837, 256, 8, 8, 40⟩,
  ⟨837, 257, 8, 8, 64⟩,
  ⟨837, 260, 8, 8, 64⟩,
  ⟨837, 261, 8, 8, 72⟩,
  ⟨837, 320, 6, 8, 64⟩,
  ⟨837, 324, 6, 8, 72⟩,
  ⟨837, 512, 8, 8, 40⟩,
  ⟨837, 513, 8, 8, 64⟩,
  ⟨837, 516, 8, 8, 64⟩,
  ⟨837, 517, 8, 8, 72⟩,
  ⟨837, 576, 6, 8, 64⟩,
  ⟨837, 580, 6, 8, 72⟩,
  ⟨837, 768, 6, 8, 58⟩,
  ⟨837, 769, 6, 8, 64⟩,
  ⟨837, 772, 6, 8, 66⟩,
  ⟨837, 773, 6, 8, 60⟩,
  ⟨837, 832, 6, 8, 62⟩,
  ⟨837, 836, 6, 8, 58⟩,
  ⟨838, 2, 8, 6, 40⟩,
  ⟨838, 4, 8, 8, 40⟩,
  ⟨838, 64, 8, 6, 38⟩,
  ⟨838, 66, 8, 8, 64⟩,
  ⟨838, 68, 8, 8, 64⟩,
  ⟨838, 256, 8, 8, 40⟩,
  ⟨838, 258, 8, 8, 64⟩,
  ⟨838, 260, 6, 8, 64⟩,
  ⟨838, 320, 8, 8, 64⟩,
  ⟨838, 322, 8, 8, 72⟩,
  ⟨838, 324, 6, 8, 72⟩,
  ⟨838, 512, 8, 8, 40⟩,
  ⟨838, 514, 8, 8, 64⟩,
  ⟨838, 516, 6, 8, 64⟩,
  ⟨838, 576, 8, 8, 64⟩,
  ⟨838, 578, 8, 8, 72⟩,
  ⟨838, 580, 6, 8, 72⟩,
  ⟨838, 768, 6, 8, 58⟩,
  ⟨838, 770, 6, 8, 64⟩,
  ⟨838, 772, 6, 8, 62⟩,
  ⟨838, 832, 6, 8, 66⟩,
  ⟨838, 834, 6, 8, 60⟩,
  ⟨838, 836, 6, 8, 58⟩,
  ⟨839, 1, 6, 6, 44⟩,
  ⟨839, 2, 6, 6, 44⟩,
  ⟨839, 4, 6, 6, 44⟩,
  ⟨839, 5, 6, 8, 70⟩,
  ⟨839, 64, 6, 6, 44⟩,
  ⟨839, 66, 6, 8, 70⟩,
  ⟨839, 68, 6, 6, 70⟩,
  ⟨839, 256, 6, 6, 44⟩,
  ⟨839, 257, 6, 8, 68⟩,
  ⟨839, 258, 6, 8, 68⟩,
  ⟨839, 260, 6, 8, 70⟩,
  ⟨839, 261, 6, 8, 82⟩,
  ⟨839, 320, 6, 8, 70⟩,
  ⟨839, 322, 6, 8, 82⟩,
  ⟨839, 324, 6, 8, 84⟩,
  ⟨839, 512, 6, 6, 44⟩,
  ⟨839, 513, 6, 8, 68⟩,
  ⟨839, 514, 6, 8, 68⟩,
  ⟨839, 516, 6, 8, 70⟩,
  ⟨839, 517, 6, 8, 82⟩,
  ⟨839, 576, 6, 8, 70⟩,
  ⟨839, 578, 6, 8, 82⟩,
  ⟨839, 580, 6, 8, 84⟩,
  ⟨839, 768, 6, 8, 68⟩,
  ⟨839, 769, 4, 8, 80⟩,
  ⟨839, 770, 4, 8, 80⟩,
  ⟨839, 772, 6, 8, 82⟩,
  ⟨839, 773, 4, 8, 80⟩,
  ⟨839, 832, 6, 8, 82⟩,
  ⟨839, 834, 4, 8, 80⟩,
  ⟨839, 836, 6, 8, 84⟩]

theorem erdos1011PriceS10A4L7Range837Keys : erdos1011PriceS10A4L7Range837Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range837Domain 837 3 := by decide +kernel

theorem erdos1011PriceS10A4L7Range837Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range837Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range837 {R J : Nat}
    (hR : 837 ≤ R ∧ R < 840) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range837Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range837Keys erdos1011PriceS10A4L7Range837Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range837
