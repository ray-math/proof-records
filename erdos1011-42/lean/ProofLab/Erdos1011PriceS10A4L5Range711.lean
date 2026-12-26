import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range711Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range711Table : List Erdos1011PriceWitness := [
  ⟨711, 1, 8, 6, 48⟩,
  ⟨711, 2, 8, 8, 48⟩,
  ⟨711, 4, 8, 6, 48⟩,
  ⟨711, 5, 6, 8, 80⟩,
  ⟨711, 64, 8, 8, 48⟩,
  ⟨711, 65, 6, 8, 78⟩,
  ⟨711, 66, 6, 8, 76⟩,
  ⟨711, 68, 6, 8, 78⟩,
  ⟨711, 69, 6, 8, 90⟩,
  ⟨711, 128, 8, 8, 48⟩,
  ⟨711, 129, 6, 8, 78⟩,
  ⟨711, 130, 6, 8, 76⟩,
  ⟨711, 132, 6, 8, 78⟩,
  ⟨711, 133, 6, 8, 90⟩,
  ⟨711, 192, 6, 8, 76⟩,
  ⟨711, 193, 6, 8, 88⟩,
  ⟨711, 194, 6, 8, 86⟩,
  ⟨711, 196, 6, 8, 88⟩,
  ⟨711, 197, 6, 8, 88⟩,
  ⟨711, 512, 8, 8, 48⟩,
  ⟨711, 513, 6, 8, 78⟩,
  ⟨711, 514, 6, 8, 76⟩,
  ⟨711, 516, 6, 8, 78⟩,
  ⟨711, 517, 6, 8, 90⟩,
  ⟨711, 576, 6, 8, 76⟩,
  ⟨711, 577, 6, 8, 88⟩,
  ⟨711, 578, 6, 8, 86⟩,
  ⟨711, 580, 6, 8, 88⟩,
  ⟨711, 581, 6, 8, 88⟩,
  ⟨711, 640, 6, 8, 76⟩,
  ⟨711, 641, 6, 8, 88⟩,
  ⟨711, 642, 6, 8, 86⟩,
  ⟨711, 644, 6, 8, 88⟩,
  ⟨711, 645, 6, 8, 88⟩,
  ⟨711, 704, 6, 8, 86⟩,
  ⟨711, 705, 6, 8, 86⟩,
  ⟨711, 706, 4, 8, 84⟩,
  ⟨711, 708, 6, 8, 86⟩,
  ⟨712, 8, 8, 8, 32⟩,
  ⟨712, 64, 8, 8, 32⟩,
  ⟨712, 72, 8, 8, 48⟩,
  ⟨712, 128, 8, 8, 32⟩,
  ⟨712, 136, 8, 8, 48⟩,
  ⟨712, 192, 8, 8, 48⟩,
  ⟨712, 200, 8, 8, 48⟩,
  ⟨712, 512, 8, 8, 32⟩,
  ⟨712, 520, 8, 8, 48⟩,
  ⟨712, 576, 8, 8, 48⟩,
  ⟨712, 584, 8, 8, 48⟩,
  ⟨712, 640, 8, 8, 48⟩,
  ⟨712, 648, 8, 8, 48⟩,
  ⟨712, 704, 6, 8, 46⟩,
  ⟨712, 712, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L5Range711Keys : erdos1011PriceS10A4L5Range711Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range711Domain 711 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range711Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range711Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range711 {R J : Nat}
    (hR : 711 ≤ R ∧ R < 713) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range711Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range711Keys erdos1011PriceS10A4L5Range711Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range711
