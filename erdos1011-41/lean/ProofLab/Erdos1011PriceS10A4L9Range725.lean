import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range725Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range725Table : List Erdos1011PriceWitness := [
  ⟨725, 1, 8, 4, 46⟩,
  ⟨725, 4, 8, 4, 46⟩,
  ⟨725, 5, 6, 6, 72⟩,
  ⟨725, 16, 8, 4, 46⟩,
  ⟨725, 17, 6, 4, 72⟩,
  ⟨725, 20, 6, 6, 72⟩,
  ⟨725, 21, 6, 6, 84⟩,
  ⟨725, 64, 6, 6, 48⟩,
  ⟨725, 65, 6, 6, 72⟩,
  ⟨725, 68, 6, 6, 72⟩,
  ⟨725, 69, 6, 6, 84⟩,
  ⟨725, 80, 6, 6, 74⟩,
  ⟨725, 81, 6, 6, 86⟩,
  ⟨725, 84, 6, 6, 88⟩,
  ⟨725, 85, 6, 6, 90⟩,
  ⟨725, 128, 6, 6, 48⟩,
  ⟨725, 129, 6, 6, 74⟩,
  ⟨725, 132, 6, 6, 72⟩,
  ⟨725, 133, 6, 6, 88⟩,
  ⟨725, 144, 6, 6, 72⟩,
  ⟨725, 145, 6, 6, 86⟩,
  ⟨725, 148, 6, 6, 84⟩,
  ⟨725, 149, 6, 6, 90⟩,
  ⟨725, 512, 6, 8, 42⟩,
  ⟨725, 513, 6, 8, 68⟩,
  ⟨725, 516, 6, 8, 68⟩,
  ⟨725, 517, 4, 8, 82⟩,
  ⟨725, 528, 6, 8, 68⟩,
  ⟨725, 529, 4, 8, 82⟩,
  ⟨725, 532, 4, 8, 82⟩,
  ⟨725, 533, 4, 8, 84⟩,
  ⟨725, 576, 4, 8, 64⟩,
  ⟨725, 577, 4, 8, 74⟩,
  ⟨725, 580, 4, 8, 74⟩,
  ⟨725, 581, 4, 8, 76⟩,
  ⟨725, 592, 4, 8, 74⟩,
  ⟨725, 593, 4, 8, 76⟩,
  ⟨725, 596, 4, 8, 76⟩,
  ⟨725, 640, 4, 8, 64⟩,
  ⟨725, 641, 4, 8, 74⟩,
  ⟨725, 644, 4, 8, 74⟩,
  ⟨725, 645, 4, 8, 76⟩,
  ⟨725, 656, 4, 8, 74⟩,
  ⟨725, 657, 4, 8, 76⟩,
  ⟨725, 660, 4, 8, 76⟩,
  ⟨726, 2, 6, 6, 44⟩,
  ⟨726, 4, 6, 6, 44⟩,
  ⟨726, 16, 6, 4, 42⟩,
  ⟨726, 18, 6, 6, 68⟩,
  ⟨726, 20, 6, 6, 68⟩,
  ⟨726, 64, 6, 6, 44⟩,
  ⟨726, 66, 6, 6, 70⟩,
  ⟨726, 68, 6, 6, 68⟩,
  ⟨726, 80, 6, 6, 68⟩,
  ⟨726, 82, 6, 6, 84⟩,
  ⟨726, 84, 6, 6, 84⟩,
  ⟨726, 128, 6, 6, 44⟩,
  ⟨726, 130, 6, 8, 68⟩,
  ⟨726, 132, 6, 6, 70⟩,
  ⟨726, 144, 6, 6, 68⟩,
  ⟨726, 146, 6, 6, 82⟩,
  ⟨726, 148, 6, 6, 84⟩,
  ⟨726, 512, 6, 8, 42⟩,
  ⟨726, 514, 4, 8, 66⟩,
  ⟨726, 516, 6, 8, 68⟩,
  ⟨726, 528, 6, 6, 68⟩,
  ⟨726, 530, 4, 8, 78⟩,
  ⟨726, 532, 6, 8, 82⟩,
  ⟨726, 576, 6, 8, 68⟩,
  ⟨726, 578, 4, 8, 74⟩,
  ⟨726, 580, 4, 8, 80⟩,
  ⟨726, 592, 6, 8, 82⟩,
  ⟨726, 594, 4, 8, 78⟩,
  ⟨726, 596, 4, 8, 84⟩,
  ⟨726, 640, 4, 8, 66⟩,
  ⟨726, 642, 4, 8, 68⟩,
  ⟨726, 644, 4, 8, 74⟩,
  ⟨726, 656, 4, 8, 78⟩,
  ⟨726, 658, 4, 8, 72⟩,
  ⟨726, 660, 4, 8, 78⟩]

theorem erdos1011PriceS10A4L9Range725Keys : erdos1011PriceS10A4L9Range725Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range725Domain 725 2 := by decide +kernel

theorem erdos1011PriceS10A4L9Range725Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range725Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range725 {R J : Nat}
    (hR : 725 ≤ R ∧ R < 727) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range725Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range725Keys erdos1011PriceS10A4L9Range725Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range725
