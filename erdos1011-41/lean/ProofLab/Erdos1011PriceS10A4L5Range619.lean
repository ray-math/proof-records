import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range619Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range619Table : List Erdos1011PriceWitness := [
  ⟨619, 1, 8, 6, 48⟩,
  ⟨619, 2, 8, 6, 48⟩,
  ⟨619, 8, 8, 4, 46⟩,
  ⟨619, 9, 8, 6, 80⟩,
  ⟨619, 10, 8, 6, 80⟩,
  ⟨619, 32, 8, 8, 48⟩,
  ⟨619, 33, 8, 8, 80⟩,
  ⟨619, 34, 8, 8, 80⟩,
  ⟨619, 40, 8, 8, 80⟩,
  ⟨619, 41, 6, 8, 96⟩,
  ⟨619, 42, 6, 8, 96⟩,
  ⟨619, 64, 8, 8, 48⟩,
  ⟨619, 65, 8, 8, 80⟩,
  ⟨619, 66, 8, 8, 80⟩,
  ⟨619, 72, 8, 8, 80⟩,
  ⟨619, 73, 6, 8, 96⟩,
  ⟨619, 74, 6, 8, 96⟩,
  ⟨619, 96, 6, 8, 76⟩,
  ⟨619, 97, 6, 8, 88⟩,
  ⟨619, 98, 6, 8, 88⟩,
  ⟨619, 104, 6, 8, 90⟩,
  ⟨619, 105, 6, 8, 90⟩,
  ⟨619, 106, 6, 8, 90⟩,
  ⟨619, 512, 8, 8, 48⟩,
  ⟨619, 513, 8, 8, 80⟩,
  ⟨619, 514, 8, 8, 80⟩,
  ⟨619, 520, 8, 8, 80⟩,
  ⟨619, 521, 6, 8, 96⟩,
  ⟨619, 522, 6, 8, 96⟩,
  ⟨619, 544, 6, 8, 76⟩,
  ⟨619, 545, 6, 8, 88⟩,
  ⟨619, 546, 6, 8, 88⟩,
  ⟨619, 552, 6, 8, 90⟩,
  ⟨619, 553, 6, 8, 90⟩,
  ⟨619, 554, 6, 8, 90⟩,
  ⟨619, 576, 6, 8, 76⟩,
  ⟨619, 577, 6, 8, 88⟩,
  ⟨619, 578, 6, 8, 88⟩,
  ⟨619, 584, 6, 8, 90⟩,
  ⟨619, 585, 6, 8, 90⟩,
  ⟨619, 586, 6, 8, 90⟩,
  ⟨619, 608, 4, 8, 82⟩,
  ⟨619, 609, 4, 8, 76⟩,
  ⟨619, 610, 4, 8, 76⟩,
  ⟨619, 616, 4, 8, 84⟩,
  ⟨620, 4, 8, 8, 40⟩,
  ⟨620, 8, 8, 8, 40⟩,
  ⟨620, 32, 8, 8, 40⟩,
  ⟨620, 36, 8, 8, 64⟩,
  ⟨620, 40, 8, 8, 64⟩,
  ⟨620, 64, 8, 8, 40⟩,
  ⟨620, 68, 8, 8, 64⟩,
  ⟨620, 72, 8, 8, 64⟩,
  ⟨620, 96, 8, 8, 64⟩,
  ⟨620, 100, 8, 8, 72⟩,
  ⟨620, 104, 8, 8, 72⟩,
  ⟨620, 512, 8, 8, 40⟩,
  ⟨620, 516, 8, 8, 64⟩,
  ⟨620, 520, 8, 8, 64⟩,
  ⟨620, 544, 8, 8, 64⟩,
  ⟨620, 548, 8, 8, 72⟩,
  ⟨620, 552, 8, 8, 72⟩,
  ⟨620, 576, 8, 8, 64⟩,
  ⟨620, 580, 8, 8, 72⟩,
  ⟨620, 584, 8, 8, 72⟩,
  ⟨620, 608, 6, 8, 68⟩,
  ⟨620, 612, 6, 8, 60⟩,
  ⟨620, 616, 6, 8, 60⟩]

theorem erdos1011PriceS10A4L5Range619Keys : erdos1011PriceS10A4L5Range619Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range619Domain 619 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range619Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range619Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range619 {R J : Nat}
    (hR : 619 ≤ R ∧ R < 621) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range619Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range619Keys erdos1011PriceS10A4L5Range619Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range619
