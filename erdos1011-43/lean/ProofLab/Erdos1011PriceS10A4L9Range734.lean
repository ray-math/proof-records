import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range734Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range734Table : List Erdos1011PriceWitness := [
  ⟨734, 2, 6, 4, 42⟩,
  ⟨734, 4, 4, 6, 42⟩,
  ⟨734, 8, 4, 6, 42⟩,
  ⟨734, 10, 4, 6, 64⟩,
  ⟨734, 16, 6, 4, 40⟩,
  ⟨734, 18, 4, 4, 66⟩,
  ⟨734, 20, 4, 6, 64⟩,
  ⟨734, 64, 6, 4, 40⟩,
  ⟨734, 66, 4, 4, 66⟩,
  ⟨734, 68, 4, 6, 64⟩,
  ⟨734, 72, 4, 6, 64⟩,
  ⟨734, 74, 4, 6, 80⟩,
  ⟨734, 80, 4, 4, 68⟩,
  ⟨734, 82, 4, 6, 82⟩,
  ⟨734, 84, 4, 6, 82⟩,
  ⟨734, 128, 6, 4, 42⟩,
  ⟨734, 130, 4, 6, 64⟩,
  ⟨734, 132, 4, 6, 64⟩,
  ⟨734, 136, 4, 6, 64⟩,
  ⟨734, 138, 4, 6, 80⟩,
  ⟨734, 144, 4, 4, 66⟩,
  ⟨734, 146, 4, 6, 78⟩,
  ⟨734, 148, 4, 6, 80⟩,
  ⟨734, 512, 4, 6, 42⟩,
  ⟨734, 514, 4, 6, 64⟩,
  ⟨734, 516, 4, 6, 64⟩,
  ⟨734, 520, 4, 6, 64⟩,
  ⟨734, 522, 4, 8, 78⟩,
  ⟨734, 528, 4, 6, 64⟩,
  ⟨734, 530, 4, 6, 80⟩,
  ⟨734, 532, 4, 8, 80⟩,
  ⟨734, 576, 4, 6, 64⟩,
  ⟨734, 578, 4, 6, 80⟩,
  ⟨734, 580, 4, 8, 80⟩,
  ⟨734, 584, 4, 8, 80⟩,
  ⟨734, 586, 3, 8, 86⟩,
  ⟨734, 592, 4, 6, 82⟩,
  ⟨734, 594, 4, 8, 90⟩,
  ⟨734, 596, 4, 8, 88⟩,
  ⟨734, 640, 4, 6, 64⟩,
  ⟨734, 642, 4, 6, 80⟩,
  ⟨734, 644, 4, 8, 78⟩,
  ⟨734, 648, 3, 8, 78⟩,
  ⟨734, 650, 3, 8, 81⟩,
  ⟨734, 656, 4, 6, 80⟩,
  ⟨734, 658, 3, 8, 88⟩,
  ⟨734, 660, 3, 8, 86⟩]

theorem erdos1011PriceS10A4L9Range734Keys : erdos1011PriceS10A4L9Range734Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range734Domain 734 1 := by decide +kernel

theorem erdos1011PriceS10A4L9Range734Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range734Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range734 {R J : Nat}
    (hR : 734 ≤ R ∧ R < 735) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range734Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range734Keys erdos1011PriceS10A4L9Range734Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range734
