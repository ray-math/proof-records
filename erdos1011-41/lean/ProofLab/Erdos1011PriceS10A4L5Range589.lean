import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range589Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range589Table : List Erdos1011PriceWitness := [
  ⟨589, 1, 8, 6, 40⟩,
  ⟨589, 4, 8, 8, 40⟩,
  ⟨589, 5, 8, 8, 64⟩,
  ⟨589, 8, 8, 8, 40⟩,
  ⟨589, 9, 8, 8, 64⟩,
  ⟨589, 64, 8, 8, 40⟩,
  ⟨589, 65, 8, 8, 64⟩,
  ⟨589, 68, 8, 8, 64⟩,
  ⟨589, 69, 8, 8, 72⟩,
  ⟨589, 72, 8, 8, 64⟩,
  ⟨589, 73, 8, 8, 72⟩,
  ⟨589, 512, 8, 8, 40⟩,
  ⟨589, 513, 8, 8, 64⟩,
  ⟨589, 516, 8, 8, 64⟩,
  ⟨589, 517, 8, 8, 72⟩,
  ⟨589, 520, 8, 8, 64⟩,
  ⟨589, 521, 8, 8, 72⟩,
  ⟨589, 576, 8, 8, 64⟩,
  ⟨589, 577, 8, 8, 72⟩,
  ⟨589, 580, 6, 8, 70⟩,
  ⟨589, 581, 6, 8, 64⟩,
  ⟨589, 584, 6, 8, 70⟩,
  ⟨589, 585, 6, 8, 64⟩,
  ⟨590, 2, 8, 8, 40⟩,
  ⟨590, 4, 8, 8, 40⟩,
  ⟨590, 8, 8, 8, 40⟩,
  ⟨590, 10, 8, 8, 64⟩,
  ⟨590, 64, 8, 8, 40⟩,
  ⟨590, 66, 8, 8, 64⟩,
  ⟨590, 68, 8, 8, 64⟩,
  ⟨590, 72, 8, 8, 64⟩,
  ⟨590, 74, 8, 8, 72⟩,
  ⟨590, 512, 8, 8, 40⟩,
  ⟨590, 514, 8, 8, 64⟩,
  ⟨590, 516, 8, 8, 64⟩,
  ⟨590, 520, 8, 8, 64⟩,
  ⟨590, 522, 8, 8, 72⟩,
  ⟨590, 576, 8, 8, 64⟩,
  ⟨590, 578, 8, 8, 72⟩,
  ⟨590, 580, 8, 8, 72⟩,
  ⟨590, 584, 8, 8, 72⟩,
  ⟨590, 586, 8, 8, 64⟩,
  ⟨591, 1, 8, 6, 48⟩,
  ⟨591, 2, 8, 8, 48⟩,
  ⟨591, 4, 8, 8, 48⟩,
  ⟨591, 5, 8, 8, 80⟩,
  ⟨591, 8, 8, 6, 48⟩,
  ⟨591, 9, 8, 8, 80⟩,
  ⟨591, 10, 8, 8, 80⟩,
  ⟨591, 64, 8, 8, 48⟩,
  ⟨591, 65, 8, 8, 80⟩,
  ⟨591, 66, 8, 8, 80⟩,
  ⟨591, 68, 8, 8, 80⟩,
  ⟨591, 69, 6, 8, 96⟩,
  ⟨591, 72, 8, 8, 80⟩,
  ⟨591, 73, 8, 8, 96⟩,
  ⟨591, 74, 6, 8, 96⟩,
  ⟨591, 512, 8, 8, 48⟩,
  ⟨591, 513, 8, 8, 80⟩,
  ⟨591, 514, 8, 8, 80⟩,
  ⟨591, 516, 8, 8, 80⟩,
  ⟨591, 517, 6, 8, 96⟩,
  ⟨591, 520, 8, 8, 80⟩,
  ⟨591, 521, 8, 8, 96⟩,
  ⟨591, 522, 6, 8, 96⟩,
  ⟨591, 576, 8, 8, 80⟩,
  ⟨591, 577, 6, 8, 96⟩,
  ⟨591, 578, 6, 8, 90⟩,
  ⟨591, 580, 6, 8, 90⟩,
  ⟨591, 581, 6, 8, 90⟩,
  ⟨591, 584, 6, 8, 96⟩,
  ⟨591, 585, 6, 8, 96⟩,
  ⟨591, 586, 6, 8, 90⟩,
  ⟨592, 16, 8, 8, 24⟩,
  ⟨592, 64, 8, 8, 24⟩,
  ⟨592, 80, 8, 8, 32⟩,
  ⟨592, 512, 8, 8, 24⟩,
  ⟨592, 528, 8, 8, 32⟩,
  ⟨592, 576, 8, 8, 32⟩,
  ⟨592, 592, 0, 8, 24⟩]

theorem erdos1011PriceS10A4L5Range589Keys : erdos1011PriceS10A4L5Range589Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range589Domain 589 4 := by decide +kernel

theorem erdos1011PriceS10A4L5Range589Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range589Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range589 {R J : Nat}
    (hR : 589 ≤ R ∧ R < 593) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range589Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range589Keys erdos1011PriceS10A4L5Range589Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range589
