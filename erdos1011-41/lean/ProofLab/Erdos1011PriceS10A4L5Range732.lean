import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range732Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range732Table : List Erdos1011PriceWitness := [
  ⟨732, 4, 8, 6, 48⟩,
  ⟨732, 8, 8, 8, 48⟩,
  ⟨732, 16, 8, 6, 48⟩,
  ⟨732, 20, 6, 8, 80⟩,
  ⟨732, 64, 8, 8, 48⟩,
  ⟨732, 68, 6, 8, 78⟩,
  ⟨732, 72, 6, 8, 76⟩,
  ⟨732, 80, 6, 8, 78⟩,
  ⟨732, 84, 6, 8, 90⟩,
  ⟨732, 128, 8, 8, 48⟩,
  ⟨732, 132, 6, 8, 78⟩,
  ⟨732, 136, 6, 8, 76⟩,
  ⟨732, 144, 6, 8, 78⟩,
  ⟨732, 148, 6, 8, 90⟩,
  ⟨732, 192, 6, 8, 76⟩,
  ⟨732, 196, 6, 8, 88⟩,
  ⟨732, 200, 6, 8, 86⟩,
  ⟨732, 208, 6, 8, 88⟩,
  ⟨732, 212, 6, 8, 88⟩,
  ⟨732, 512, 8, 8, 48⟩,
  ⟨732, 516, 6, 8, 78⟩,
  ⟨732, 520, 6, 8, 76⟩,
  ⟨732, 528, 6, 8, 78⟩,
  ⟨732, 532, 6, 8, 90⟩,
  ⟨732, 576, 6, 8, 76⟩,
  ⟨732, 580, 6, 8, 88⟩,
  ⟨732, 584, 6, 8, 86⟩,
  ⟨732, 592, 6, 8, 88⟩,
  ⟨732, 596, 6, 8, 88⟩,
  ⟨732, 640, 6, 8, 76⟩,
  ⟨732, 644, 6, 8, 88⟩,
  ⟨732, 648, 6, 8, 86⟩,
  ⟨732, 656, 6, 8, 88⟩,
  ⟨732, 660, 6, 8, 88⟩,
  ⟨732, 704, 6, 8, 86⟩,
  ⟨732, 708, 6, 8, 86⟩,
  ⟨732, 712, 4, 8, 84⟩,
  ⟨732, 720, 6, 8, 86⟩]

theorem erdos1011PriceS10A4L5Range732Keys : erdos1011PriceS10A4L5Range732Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range732Domain 732 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range732Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range732Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range732 {R J : Nat}
    (hR : 732 ≤ R ∧ R < 733) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range732Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range732Keys erdos1011PriceS10A4L5Range732Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range732
