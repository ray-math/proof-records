import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range794Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range794Table : List Erdos1011PriceWitness := [
  ⟨794, 2, 8, 4, 38⟩,
  ⟨794, 8, 8, 6, 40⟩,
  ⟨794, 10, 8, 6, 64⟩,
  ⟨794, 16, 8, 8, 40⟩,
  ⟨794, 18, 6, 6, 64⟩,
  ⟨794, 256, 8, 6, 38⟩,
  ⟨794, 258, 8, 6, 60⟩,
  ⟨794, 264, 8, 6, 62⟩,
  ⟨794, 266, 8, 8, 72⟩,
  ⟨794, 272, 6, 8, 64⟩,
  ⟨794, 274, 6, 8, 72⟩,
  ⟨794, 512, 6, 8, 38⟩,
  ⟨794, 514, 6, 8, 58⟩,
  ⟨794, 520, 6, 8, 56⟩,
  ⟨794, 522, 6, 8, 64⟩,
  ⟨794, 528, 6, 8, 54⟩,
  ⟨794, 530, 6, 8, 62⟩,
  ⟨794, 768, 6, 8, 58⟩,
  ⟨794, 770, 6, 8, 66⟩,
  ⟨794, 776, 6, 8, 64⟩,
  ⟨794, 778, 6, 8, 60⟩,
  ⟨794, 784, 4, 8, 62⟩,
  ⟨794, 786, 6, 8, 58⟩,
  ⟨795, 1, 6, 6, 40⟩,
  ⟨795, 2, 6, 4, 40⟩,
  ⟨795, 8, 6, 4, 40⟩,
  ⟨795, 9, 6, 6, 66⟩,
  ⟨795, 10, 6, 6, 66⟩,
  ⟨795, 16, 6, 6, 40⟩,
  ⟨795, 17, 6, 8, 66⟩,
  ⟨795, 18, 6, 6, 64⟩,
  ⟨795, 256, 6, 6, 40⟩,
  ⟨795, 258, 6, 6, 64⟩,
  ⟨795, 264, 6, 6, 64⟩,
  ⟨795, 266, 6, 6, 82⟩,
  ⟨795, 272, 6, 6, 66⟩,
  ⟨795, 274, 6, 6, 80⟩,
  ⟨795, 512, 6, 6, 40⟩,
  ⟨795, 513, 4, 8, 60⟩,
  ⟨795, 514, 6, 6, 66⟩,
  ⟨795, 520, 6, 6, 66⟩,
  ⟨795, 521, 4, 8, 70⟩,
  ⟨795, 522, 4, 8, 80⟩,
  ⟨795, 528, 6, 8, 66⟩,
  ⟨795, 529, 4, 8, 68⟩,
  ⟨795, 530, 4, 8, 78⟩,
  ⟨795, 768, 6, 8, 66⟩,
  ⟨795, 770, 4, 8, 78⟩,
  ⟨795, 776, 4, 8, 78⟩,
  ⟨795, 778, 4, 8, 80⟩,
  ⟨795, 784, 4, 8, 76⟩,
  ⟨795, 786, 4, 8, 78⟩,
  ⟨796, 4, 6, 6, 40⟩,
  ⟨796, 8, 6, 8, 38⟩,
  ⟨796, 16, 8, 6, 38⟩,
  ⟨796, 20, 6, 8, 60⟩,
  ⟨796, 256, 8, 6, 38⟩,
  ⟨796, 260, 6, 6, 58⟩,
  ⟨796, 264, 6, 8, 58⟩,
  ⟨796, 272, 6, 6, 60⟩,
  ⟨796, 276, 6, 8, 68⟩,
  ⟨796, 512, 6, 8, 38⟩,
  ⟨796, 516, 6, 8, 56⟩,
  ⟨796, 520, 6, 8, 54⟩,
  ⟨796, 528, 6, 8, 58⟩,
  ⟨796, 532, 6, 8, 64⟩,
  ⟨796, 768, 6, 8, 58⟩,
  ⟨796, 772, 6, 8, 64⟩,
  ⟨796, 776, 6, 8, 62⟩,
  ⟨796, 784, 6, 8, 66⟩,
  ⟨796, 788, 6, 8, 60⟩]

theorem erdos1011PriceS10A4L9Range794Keys : erdos1011PriceS10A4L9Range794Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range794Domain 794 3 := by decide +kernel

theorem erdos1011PriceS10A4L9Range794Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range794Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range794 {R J : Nat}
    (hR : 794 ≤ R ∧ R < 797) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range794Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range794Keys erdos1011PriceS10A4L9Range794Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range794
