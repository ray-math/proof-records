import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range663Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range663Table : List Erdos1011PriceWitness := [
  ⟨663, 1, 8, 6, 48⟩,
  ⟨663, 2, 6, 8, 48⟩,
  ⟨663, 4, 8, 6, 46⟩,
  ⟨663, 5, 6, 6, 76⟩,
  ⟨663, 16, 8, 4, 46⟩,
  ⟨663, 17, 6, 6, 74⟩,
  ⟨663, 18, 6, 8, 74⟩,
  ⟨663, 20, 6, 6, 76⟩,
  ⟨663, 21, 6, 8, 90⟩,
  ⟨663, 128, 6, 8, 48⟩,
  ⟨663, 129, 6, 8, 72⟩,
  ⟨663, 130, 6, 8, 70⟩,
  ⟨663, 132, 6, 8, 74⟩,
  ⟨663, 133, 6, 8, 86⟩,
  ⟨663, 144, 6, 8, 74⟩,
  ⟨663, 145, 6, 8, 86⟩,
  ⟨663, 146, 6, 8, 84⟩,
  ⟨663, 148, 6, 8, 88⟩,
  ⟨663, 149, 6, 8, 88⟩,
  ⟨663, 512, 6, 8, 48⟩,
  ⟨663, 513, 6, 8, 72⟩,
  ⟨663, 514, 6, 8, 70⟩,
  ⟨663, 516, 6, 8, 74⟩,
  ⟨663, 517, 6, 8, 86⟩,
  ⟨663, 528, 6, 8, 74⟩,
  ⟨663, 529, 6, 8, 86⟩,
  ⟨663, 530, 6, 8, 84⟩,
  ⟨663, 532, 6, 8, 88⟩,
  ⟨663, 533, 6, 8, 88⟩,
  ⟨663, 640, 6, 8, 70⟩,
  ⟨663, 641, 6, 8, 82⟩,
  ⟨663, 642, 4, 8, 76⟩,
  ⟨663, 644, 6, 8, 84⟩,
  ⟨663, 645, 4, 8, 84⟩,
  ⟨663, 656, 6, 8, 84⟩,
  ⟨663, 657, 6, 8, 84⟩,
  ⟨663, 658, 4, 8, 78⟩,
  ⟨663, 660, 6, 8, 86⟩,
  ⟨664, 8, 8, 8, 32⟩,
  ⟨664, 16, 8, 8, 32⟩,
  ⟨664, 128, 8, 8, 32⟩,
  ⟨664, 136, 8, 8, 48⟩,
  ⟨664, 144, 8, 8, 48⟩,
  ⟨664, 512, 8, 8, 32⟩,
  ⟨664, 520, 8, 8, 48⟩,
  ⟨664, 528, 8, 8, 48⟩,
  ⟨664, 640, 8, 8, 48⟩,
  ⟨664, 648, 6, 8, 48⟩,
  ⟨664, 656, 6, 8, 48⟩,
  ⟨665, 1, 8, 6, 40⟩,
  ⟨665, 8, 8, 8, 40⟩,
  ⟨665, 9, 8, 8, 64⟩,
  ⟨665, 16, 8, 8, 40⟩,
  ⟨665, 17, 8, 8, 64⟩,
  ⟨665, 128, 8, 8, 40⟩,
  ⟨665, 129, 8, 8, 64⟩,
  ⟨665, 136, 8, 8, 64⟩,
  ⟨665, 137, 6, 8, 72⟩,
  ⟨665, 144, 8, 8, 64⟩,
  ⟨665, 145, 6, 8, 72⟩,
  ⟨665, 512, 8, 8, 40⟩,
  ⟨665, 513, 8, 8, 64⟩,
  ⟨665, 520, 8, 8, 64⟩,
  ⟨665, 521, 6, 8, 72⟩,
  ⟨665, 528, 8, 8, 64⟩,
  ⟨665, 529, 6, 8, 72⟩,
  ⟨665, 640, 6, 8, 62⟩,
  ⟨665, 641, 6, 8, 68⟩,
  ⟨665, 648, 6, 8, 66⟩,
  ⟨665, 649, 6, 8, 60⟩,
  ⟨665, 656, 6, 8, 66⟩,
  ⟨665, 657, 6, 8, 60⟩]

theorem erdos1011PriceS10A4L7Range663Keys : erdos1011PriceS10A4L7Range663Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range663Domain 663 3 := by decide +kernel

theorem erdos1011PriceS10A4L7Range663Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range663Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range663 {R J : Nat}
    (hR : 663 ≤ R ∧ R < 666) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range663Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range663Keys erdos1011PriceS10A4L7Range663Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range663
