import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range619Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range619Table : List Erdos1011PriceWitness := [
  ⟨619, 1, 8, 8, 48⟩,
  ⟨619, 2, 8, 6, 48⟩,
  ⟨619, 8, 8, 4, 46⟩,
  ⟨619, 9, 8, 8, 80⟩,
  ⟨619, 10, 8, 6, 80⟩,
  ⟨619, 32, 8, 6, 48⟩,
  ⟨619, 33, 8, 8, 80⟩,
  ⟨619, 34, 8, 8, 80⟩,
  ⟨619, 40, 8, 6, 80⟩,
  ⟨619, 41, 6, 8, 96⟩,
  ⟨619, 42, 8, 8, 96⟩,
  ⟨619, 64, 8, 8, 48⟩,
  ⟨619, 66, 8, 8, 80⟩,
  ⟨619, 72, 8, 8, 80⟩,
  ⟨619, 74, 6, 8, 96⟩,
  ⟨619, 512, 8, 8, 48⟩,
  ⟨619, 513, 6, 8, 76⟩,
  ⟨619, 514, 8, 8, 80⟩,
  ⟨619, 520, 8, 8, 80⟩,
  ⟨619, 521, 6, 8, 90⟩,
  ⟨619, 522, 6, 8, 96⟩,
  ⟨619, 544, 8, 8, 80⟩,
  ⟨619, 545, 6, 8, 88⟩,
  ⟨619, 546, 6, 8, 94⟩,
  ⟨619, 552, 6, 8, 96⟩,
  ⟨619, 553, 6, 8, 90⟩,
  ⟨619, 554, 6, 8, 96⟩,
  ⟨619, 576, 6, 8, 76⟩,
  ⟨619, 578, 6, 8, 88⟩,
  ⟨619, 584, 6, 8, 90⟩,
  ⟨619, 586, 6, 8, 90⟩,
  ⟨620, 4, 8, 8, 40⟩,
  ⟨620, 8, 8, 8, 40⟩,
  ⟨620, 32, 8, 8, 40⟩,
  ⟨620, 36, 8, 8, 64⟩,
  ⟨620, 40, 8, 8, 64⟩,
  ⟨620, 64, 8, 8, 40⟩,
  ⟨620, 68, 8, 8, 64⟩,
  ⟨620, 72, 8, 8, 64⟩,
  ⟨620, 512, 8, 8, 40⟩,
  ⟨620, 516, 8, 8, 64⟩,
  ⟨620, 520, 8, 8, 64⟩,
  ⟨620, 544, 8, 8, 64⟩,
  ⟨620, 548, 6, 8, 72⟩,
  ⟨620, 552, 8, 8, 72⟩,
  ⟨620, 576, 8, 8, 64⟩,
  ⟨620, 580, 6, 8, 68⟩,
  ⟨620, 584, 6, 8, 72⟩,
  ⟨621, 1, 8, 6, 48⟩,
  ⟨621, 4, 8, 6, 48⟩,
  ⟨621, 5, 8, 8, 80⟩,
  ⟨621, 8, 8, 6, 48⟩,
  ⟨621, 9, 8, 8, 80⟩,
  ⟨621, 32, 8, 6, 48⟩,
  ⟨621, 33, 8, 8, 80⟩,
  ⟨621, 36, 8, 8, 80⟩,
  ⟨621, 37, 6, 8, 96⟩,
  ⟨621, 40, 8, 8, 80⟩,
  ⟨621, 41, 6, 8, 96⟩,
  ⟨621, 64, 8, 8, 48⟩,
  ⟨621, 68, 6, 8, 78⟩,
  ⟨621, 72, 6, 8, 78⟩,
  ⟨621, 512, 8, 8, 48⟩,
  ⟨621, 513, 6, 8, 78⟩,
  ⟨621, 516, 6, 8, 78⟩,
  ⟨621, 517, 6, 8, 90⟩,
  ⟨621, 520, 6, 8, 78⟩,
  ⟨621, 521, 6, 8, 90⟩,
  ⟨621, 544, 6, 8, 78⟩,
  ⟨621, 545, 6, 8, 90⟩,
  ⟨621, 548, 6, 8, 90⟩,
  ⟨621, 549, 6, 8, 90⟩,
  ⟨621, 552, 6, 8, 90⟩,
  ⟨621, 553, 6, 8, 90⟩,
  ⟨621, 576, 6, 8, 72⟩,
  ⟨621, 580, 6, 8, 84⟩,
  ⟨621, 584, 6, 8, 84⟩]

theorem erdos1011PriceS10A4L7Range619Keys : erdos1011PriceS10A4L7Range619Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range619Domain 619 3 := by decide +kernel

theorem erdos1011PriceS10A4L7Range619Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range619Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range619 {R J : Nat}
    (hR : 619 ≤ R ∧ R < 622) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range619Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range619Keys erdos1011PriceS10A4L7Range619Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range619
