import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range718Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range718Table : List Erdos1011PriceWitness := [
  ⟨718, 2, 8, 6, 48⟩,
  ⟨718, 4, 8, 8, 48⟩,
  ⟨718, 8, 8, 6, 48⟩,
  ⟨718, 10, 6, 8, 80⟩,
  ⟨718, 64, 8, 8, 48⟩,
  ⟨718, 66, 6, 8, 78⟩,
  ⟨718, 68, 6, 8, 76⟩,
  ⟨718, 72, 6, 8, 78⟩,
  ⟨718, 74, 6, 8, 90⟩,
  ⟨718, 128, 8, 8, 48⟩,
  ⟨718, 130, 6, 8, 78⟩,
  ⟨718, 132, 6, 8, 76⟩,
  ⟨718, 136, 6, 8, 78⟩,
  ⟨718, 138, 6, 8, 90⟩,
  ⟨718, 192, 6, 8, 76⟩,
  ⟨718, 194, 6, 8, 88⟩,
  ⟨718, 196, 6, 8, 86⟩,
  ⟨718, 200, 6, 8, 88⟩,
  ⟨718, 202, 6, 8, 88⟩,
  ⟨718, 512, 8, 8, 48⟩,
  ⟨718, 514, 6, 8, 78⟩,
  ⟨718, 516, 6, 8, 76⟩,
  ⟨718, 520, 6, 8, 78⟩,
  ⟨718, 522, 6, 8, 90⟩,
  ⟨718, 576, 6, 8, 76⟩,
  ⟨718, 578, 6, 8, 88⟩,
  ⟨718, 580, 6, 8, 86⟩,
  ⟨718, 584, 6, 8, 88⟩,
  ⟨718, 586, 6, 8, 88⟩,
  ⟨718, 640, 6, 8, 76⟩,
  ⟨718, 642, 6, 8, 88⟩,
  ⟨718, 644, 6, 8, 86⟩,
  ⟨718, 648, 6, 8, 88⟩,
  ⟨718, 650, 6, 8, 88⟩,
  ⟨718, 704, 6, 8, 86⟩,
  ⟨718, 706, 6, 8, 86⟩,
  ⟨718, 708, 4, 8, 84⟩,
  ⟨718, 712, 6, 8, 86⟩]

theorem erdos1011PriceS10A4L5Range718Keys : erdos1011PriceS10A4L5Range718Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range718Domain 718 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range718Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range718Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range718 {R J : Nat}
    (hR : 718 ≤ R ∧ R < 719) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range718Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range718Keys erdos1011PriceS10A4L5Range718Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range718
