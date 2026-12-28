import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range653Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range653Table : List Erdos1011PriceWitness := [
  ⟨653, 1, 8, 6, 40⟩,
  ⟨653, 4, 8, 8, 40⟩,
  ⟨653, 5, 8, 8, 64⟩,
  ⟨653, 8, 8, 8, 40⟩,
  ⟨653, 9, 8, 8, 64⟩,
  ⟨653, 128, 8, 8, 40⟩,
  ⟨653, 129, 8, 8, 64⟩,
  ⟨653, 132, 8, 8, 64⟩,
  ⟨653, 133, 8, 8, 72⟩,
  ⟨653, 136, 8, 8, 64⟩,
  ⟨653, 137, 8, 8, 72⟩,
  ⟨653, 512, 8, 8, 40⟩,
  ⟨653, 513, 8, 8, 64⟩,
  ⟨653, 516, 8, 8, 64⟩,
  ⟨653, 517, 8, 8, 72⟩,
  ⟨653, 520, 8, 8, 64⟩,
  ⟨653, 521, 8, 8, 72⟩,
  ⟨653, 640, 8, 8, 64⟩,
  ⟨653, 641, 8, 8, 72⟩,
  ⟨653, 644, 6, 8, 70⟩,
  ⟨653, 645, 6, 8, 64⟩,
  ⟨653, 648, 6, 8, 70⟩,
  ⟨653, 649, 6, 8, 64⟩,
  ⟨654, 2, 8, 8, 40⟩,
  ⟨654, 4, 8, 8, 40⟩,
  ⟨654, 8, 8, 8, 40⟩,
  ⟨654, 10, 8, 8, 64⟩,
  ⟨654, 128, 8, 8, 40⟩,
  ⟨654, 130, 8, 8, 64⟩,
  ⟨654, 132, 8, 8, 64⟩,
  ⟨654, 136, 8, 8, 64⟩,
  ⟨654, 138, 8, 8, 72⟩,
  ⟨654, 512, 8, 8, 40⟩,
  ⟨654, 514, 8, 8, 64⟩,
  ⟨654, 516, 8, 8, 64⟩,
  ⟨654, 520, 8, 8, 64⟩,
  ⟨654, 522, 8, 8, 72⟩,
  ⟨654, 640, 8, 8, 64⟩,
  ⟨654, 642, 8, 8, 72⟩,
  ⟨654, 644, 8, 8, 72⟩,
  ⟨654, 648, 8, 8, 72⟩,
  ⟨654, 650, 8, 8, 64⟩,
  ⟨655, 1, 8, 6, 48⟩,
  ⟨655, 2, 8, 8, 48⟩,
  ⟨655, 4, 8, 8, 48⟩,
  ⟨655, 5, 8, 8, 80⟩,
  ⟨655, 8, 8, 6, 48⟩,
  ⟨655, 9, 8, 8, 80⟩,
  ⟨655, 10, 8, 8, 80⟩,
  ⟨655, 128, 8, 8, 48⟩,
  ⟨655, 129, 8, 8, 80⟩,
  ⟨655, 130, 8, 8, 80⟩,
  ⟨655, 132, 8, 8, 80⟩,
  ⟨655, 133, 6, 8, 96⟩,
  ⟨655, 136, 8, 8, 80⟩,
  ⟨655, 137, 8, 8, 96⟩,
  ⟨655, 138, 6, 8, 96⟩,
  ⟨655, 512, 8, 8, 48⟩,
  ⟨655, 513, 8, 8, 80⟩,
  ⟨655, 514, 8, 8, 80⟩,
  ⟨655, 516, 8, 8, 80⟩,
  ⟨655, 517, 6, 8, 96⟩,
  ⟨655, 520, 8, 8, 80⟩,
  ⟨655, 521, 8, 8, 96⟩,
  ⟨655, 522, 6, 8, 96⟩,
  ⟨655, 640, 8, 8, 80⟩,
  ⟨655, 641, 6, 8, 96⟩,
  ⟨655, 642, 6, 8, 90⟩,
  ⟨655, 644, 6, 8, 90⟩,
  ⟨655, 645, 6, 8, 90⟩,
  ⟨655, 648, 6, 8, 96⟩,
  ⟨655, 649, 6, 8, 96⟩,
  ⟨655, 650, 6, 8, 90⟩,
  ⟨656, 16, 8, 8, 24⟩,
  ⟨656, 128, 8, 8, 24⟩,
  ⟨656, 144, 8, 8, 32⟩,
  ⟨656, 512, 8, 8, 24⟩,
  ⟨656, 528, 8, 8, 32⟩,
  ⟨656, 640, 8, 8, 32⟩,
  ⟨656, 656, 0, 8, 24⟩]

theorem erdos1011PriceS10A4L5Range653Keys : erdos1011PriceS10A4L5Range653Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range653Domain 653 4 := by decide +kernel

theorem erdos1011PriceS10A4L5Range653Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range653Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range653 {R J : Nat}
    (hR : 653 ≤ R ∧ R < 657) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range653Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range653Keys erdos1011PriceS10A4L5Range653Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range653
