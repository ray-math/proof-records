import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range679Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range679Table : List Erdos1011PriceWitness := [
  ⟨679, 1, 6, 6, 46⟩,
  ⟨679, 2, 6, 8, 44⟩,
  ⟨679, 4, 6, 6, 46⟩,
  ⟨679, 5, 6, 6, 72⟩,
  ⟨679, 32, 6, 4, 46⟩,
  ⟨679, 33, 6, 6, 70⟩,
  ⟨679, 34, 6, 8, 70⟩,
  ⟨679, 36, 6, 6, 70⟩,
  ⟨679, 37, 6, 6, 84⟩,
  ⟨679, 128, 6, 4, 44⟩,
  ⟨679, 129, 6, 6, 70⟩,
  ⟨679, 130, 6, 6, 70⟩,
  ⟨679, 132, 6, 6, 70⟩,
  ⟨679, 133, 6, 6, 86⟩,
  ⟨679, 160, 6, 4, 70⟩,
  ⟨679, 161, 6, 6, 84⟩,
  ⟨679, 162, 6, 8, 84⟩,
  ⟨679, 164, 6, 6, 82⟩,
  ⟨679, 165, 6, 8, 88⟩,
  ⟨679, 512, 6, 8, 44⟩,
  ⟨679, 513, 6, 8, 70⟩,
  ⟨679, 514, 4, 8, 64⟩,
  ⟨679, 516, 6, 8, 68⟩,
  ⟨679, 517, 4, 8, 80⟩,
  ⟨679, 544, 6, 8, 70⟩,
  ⟨679, 545, 6, 8, 84⟩,
  ⟨679, 546, 4, 8, 74⟩,
  ⟨679, 548, 4, 8, 82⟩,
  ⟨679, 549, 4, 8, 82⟩,
  ⟨679, 640, 6, 6, 70⟩,
  ⟨679, 641, 6, 8, 84⟩,
  ⟨679, 642, 4, 8, 76⟩,
  ⟨679, 644, 6, 8, 82⟩,
  ⟨679, 645, 4, 8, 84⟩,
  ⟨679, 672, 6, 8, 84⟩,
  ⟨679, 673, 6, 8, 86⟩,
  ⟨679, 674, 4, 8, 78⟩,
  ⟨679, 676, 6, 8, 84⟩,
  ⟨680, 8, 8, 6, 32⟩,
  ⟨680, 32, 8, 6, 30⟩,
  ⟨680, 40, 8, 6, 48⟩,
  ⟨680, 128, 8, 6, 32⟩,
  ⟨680, 136, 8, 6, 48⟩,
  ⟨680, 160, 8, 6, 48⟩,
  ⟨680, 168, 8, 8, 48⟩,
  ⟨680, 512, 6, 8, 30⟩,
  ⟨680, 520, 6, 8, 42⟩,
  ⟨680, 544, 6, 8, 44⟩,
  ⟨680, 552, 6, 8, 44⟩,
  ⟨680, 640, 6, 8, 42⟩,
  ⟨680, 648, 4, 8, 42⟩,
  ⟨680, 672, 6, 8, 44⟩,
  ⟨680, 680, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L9Range679Keys : erdos1011PriceS10A4L9Range679Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range679Domain 679 2 := by decide +kernel

theorem erdos1011PriceS10A4L9Range679Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range679Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range679 {R J : Nat}
    (hR : 679 ≤ R ∧ R < 681) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range679Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range679Keys erdos1011PriceS10A4L9Range679Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range679
