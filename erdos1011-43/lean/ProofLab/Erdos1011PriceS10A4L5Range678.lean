import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range678Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range678Table : List Erdos1011PriceWitness := [
  ⟨678, 2, 8, 8, 40⟩,
  ⟨678, 4, 8, 8, 40⟩,
  ⟨678, 32, 8, 8, 40⟩,
  ⟨678, 34, 8, 8, 64⟩,
  ⟨678, 36, 8, 8, 64⟩,
  ⟨678, 128, 8, 8, 40⟩,
  ⟨678, 130, 8, 8, 64⟩,
  ⟨678, 132, 8, 8, 64⟩,
  ⟨678, 160, 8, 8, 64⟩,
  ⟨678, 162, 8, 8, 72⟩,
  ⟨678, 164, 8, 8, 72⟩,
  ⟨678, 512, 8, 8, 40⟩,
  ⟨678, 514, 8, 8, 64⟩,
  ⟨678, 516, 8, 8, 64⟩,
  ⟨678, 544, 8, 8, 64⟩,
  ⟨678, 546, 8, 8, 72⟩,
  ⟨678, 548, 8, 8, 72⟩,
  ⟨678, 640, 8, 8, 64⟩,
  ⟨678, 642, 8, 8, 72⟩,
  ⟨678, 644, 8, 8, 72⟩,
  ⟨678, 672, 6, 8, 68⟩,
  ⟨678, 674, 6, 8, 60⟩,
  ⟨678, 676, 6, 8, 60⟩,
  ⟨679, 1, 8, 6, 48⟩,
  ⟨679, 2, 8, 8, 48⟩,
  ⟨679, 4, 8, 6, 48⟩,
  ⟨679, 5, 6, 8, 80⟩,
  ⟨679, 32, 8, 8, 48⟩,
  ⟨679, 33, 6, 8, 78⟩,
  ⟨679, 34, 6, 8, 76⟩,
  ⟨679, 36, 6, 8, 78⟩,
  ⟨679, 37, 6, 8, 90⟩,
  ⟨679, 128, 8, 8, 48⟩,
  ⟨679, 129, 6, 8, 78⟩,
  ⟨679, 130, 6, 8, 76⟩,
  ⟨679, 132, 6, 8, 78⟩,
  ⟨679, 133, 6, 8, 90⟩,
  ⟨679, 160, 6, 8, 76⟩,
  ⟨679, 161, 6, 8, 88⟩,
  ⟨679, 162, 6, 8, 86⟩,
  ⟨679, 164, 6, 8, 88⟩,
  ⟨679, 165, 6, 8, 88⟩,
  ⟨679, 512, 8, 8, 48⟩,
  ⟨679, 513, 6, 8, 78⟩,
  ⟨679, 514, 6, 8, 76⟩,
  ⟨679, 516, 6, 8, 78⟩,
  ⟨679, 517, 6, 8, 90⟩,
  ⟨679, 544, 6, 8, 76⟩,
  ⟨679, 545, 6, 8, 88⟩,
  ⟨679, 546, 6, 8, 86⟩,
  ⟨679, 548, 6, 8, 88⟩,
  ⟨679, 549, 6, 8, 88⟩,
  ⟨679, 640, 6, 8, 76⟩,
  ⟨679, 641, 6, 8, 88⟩,
  ⟨679, 642, 6, 8, 86⟩,
  ⟨679, 644, 6, 8, 88⟩,
  ⟨679, 645, 6, 8, 88⟩,
  ⟨679, 672, 6, 8, 86⟩,
  ⟨679, 673, 6, 8, 86⟩,
  ⟨679, 674, 4, 8, 84⟩,
  ⟨679, 676, 6, 8, 86⟩,
  ⟨680, 8, 8, 8, 32⟩,
  ⟨680, 32, 8, 8, 32⟩,
  ⟨680, 40, 8, 8, 48⟩,
  ⟨680, 128, 8, 8, 32⟩,
  ⟨680, 136, 8, 8, 48⟩,
  ⟨680, 160, 8, 8, 48⟩,
  ⟨680, 168, 8, 8, 48⟩,
  ⟨680, 512, 8, 8, 32⟩,
  ⟨680, 520, 8, 8, 48⟩,
  ⟨680, 544, 8, 8, 48⟩,
  ⟨680, 552, 8, 8, 48⟩,
  ⟨680, 640, 8, 8, 48⟩,
  ⟨680, 648, 8, 8, 48⟩,
  ⟨680, 672, 6, 8, 46⟩,
  ⟨680, 680, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L5Range678Keys : erdos1011PriceS10A4L5Range678Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range678Domain 678 3 := by decide +kernel

theorem erdos1011PriceS10A4L5Range678Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range678Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range678 {R J : Nat}
    (hR : 678 ≤ R ∧ R < 681) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range678Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range678Keys erdos1011PriceS10A4L5Range678Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range678
