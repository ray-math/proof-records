import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range679Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range679Table : List Erdos1011PriceWitness := [
  ⟨679, 1, 8, 6, 46⟩,
  ⟨679, 2, 6, 8, 48⟩,
  ⟨679, 4, 8, 6, 48⟩,
  ⟨679, 5, 6, 6, 76⟩,
  ⟨679, 32, 8, 4, 46⟩,
  ⟨679, 33, 6, 6, 76⟩,
  ⟨679, 34, 6, 8, 74⟩,
  ⟨679, 36, 6, 6, 74⟩,
  ⟨679, 37, 6, 8, 90⟩,
  ⟨679, 128, 6, 8, 48⟩,
  ⟨679, 129, 6, 8, 74⟩,
  ⟨679, 130, 6, 8, 70⟩,
  ⟨679, 132, 6, 8, 72⟩,
  ⟨679, 133, 6, 8, 86⟩,
  ⟨679, 160, 6, 8, 74⟩,
  ⟨679, 161, 6, 8, 88⟩,
  ⟨679, 162, 6, 8, 84⟩,
  ⟨679, 164, 6, 8, 86⟩,
  ⟨679, 165, 6, 8, 88⟩,
  ⟨679, 512, 6, 8, 48⟩,
  ⟨679, 513, 6, 8, 74⟩,
  ⟨679, 514, 6, 8, 70⟩,
  ⟨679, 516, 6, 8, 72⟩,
  ⟨679, 517, 6, 8, 86⟩,
  ⟨679, 544, 6, 8, 74⟩,
  ⟨679, 545, 6, 8, 88⟩,
  ⟨679, 546, 6, 8, 84⟩,
  ⟨679, 548, 6, 8, 86⟩,
  ⟨679, 549, 6, 8, 88⟩,
  ⟨679, 640, 6, 8, 70⟩,
  ⟨679, 641, 6, 8, 84⟩,
  ⟨679, 642, 4, 8, 76⟩,
  ⟨679, 644, 6, 8, 82⟩,
  ⟨679, 645, 4, 8, 84⟩,
  ⟨679, 672, 6, 8, 84⟩,
  ⟨679, 673, 6, 8, 86⟩,
  ⟨679, 674, 4, 8, 78⟩,
  ⟨679, 676, 6, 8, 84⟩,
  ⟨680, 8, 8, 6, 32⟩,
  ⟨680, 32, 8, 6, 32⟩,
  ⟨680, 40, 8, 8, 48⟩,
  ⟨680, 128, 8, 8, 32⟩,
  ⟨680, 136, 8, 8, 48⟩,
  ⟨680, 160, 8, 8, 48⟩,
  ⟨680, 168, 8, 8, 48⟩,
  ⟨680, 512, 8, 8, 32⟩,
  ⟨680, 520, 8, 8, 48⟩,
  ⟨680, 544, 8, 8, 48⟩,
  ⟨680, 552, 8, 8, 48⟩,
  ⟨680, 640, 6, 8, 44⟩,
  ⟨680, 648, 6, 8, 44⟩,
  ⟨680, 672, 6, 8, 44⟩,
  ⟨680, 680, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L7Range679Keys : erdos1011PriceS10A4L7Range679Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range679Domain 679 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range679Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range679Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range679 {R J : Nat}
    (hR : 679 ≤ R ∧ R < 681) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range679Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range679Keys erdos1011PriceS10A4L7Range679Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range679
