import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range726Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range726Table : List Erdos1011PriceWitness := [
  ⟨726, 2, 8, 6, 48⟩,
  ⟨726, 4, 8, 6, 48⟩,
  ⟨726, 16, 8, 4, 46⟩,
  ⟨726, 18, 8, 6, 78⟩,
  ⟨726, 20, 8, 6, 80⟩,
  ⟨726, 64, 8, 4, 46⟩,
  ⟨726, 66, 8, 6, 80⟩,
  ⟨726, 68, 8, 6, 78⟩,
  ⟨726, 80, 8, 6, 76⟩,
  ⟨726, 82, 6, 6, 96⟩,
  ⟨726, 84, 6, 6, 96⟩,
  ⟨726, 128, 8, 8, 48⟩,
  ⟨726, 130, 6, 8, 74⟩,
  ⟨726, 132, 6, 8, 74⟩,
  ⟨726, 144, 6, 8, 76⟩,
  ⟨726, 146, 6, 8, 88⟩,
  ⟨726, 148, 6, 8, 88⟩,
  ⟨726, 192, 6, 8, 76⟩,
  ⟨726, 194, 6, 8, 88⟩,
  ⟨726, 196, 6, 8, 88⟩,
  ⟨726, 208, 6, 8, 90⟩,
  ⟨726, 210, 6, 8, 90⟩,
  ⟨726, 212, 6, 8, 90⟩,
  ⟨726, 512, 8, 8, 48⟩,
  ⟨726, 514, 6, 8, 74⟩,
  ⟨726, 516, 6, 8, 74⟩,
  ⟨726, 528, 6, 8, 76⟩,
  ⟨726, 530, 6, 8, 88⟩,
  ⟨726, 532, 6, 8, 88⟩,
  ⟨726, 576, 6, 8, 76⟩,
  ⟨726, 578, 6, 8, 88⟩,
  ⟨726, 580, 6, 8, 88⟩,
  ⟨726, 592, 6, 8, 90⟩,
  ⟨726, 594, 6, 8, 90⟩,
  ⟨726, 596, 6, 8, 90⟩,
  ⟨726, 640, 6, 8, 68⟩,
  ⟨726, 642, 4, 8, 74⟩,
  ⟨726, 644, 4, 8, 74⟩,
  ⟨726, 656, 4, 8, 82⟩,
  ⟨726, 658, 4, 8, 76⟩,
  ⟨726, 660, 4, 8, 76⟩,
  ⟨726, 704, 4, 8, 82⟩,
  ⟨726, 706, 4, 8, 76⟩,
  ⟨726, 708, 4, 8, 76⟩,
  ⟨726, 720, 4, 8, 84⟩]

theorem erdos1011PriceS10A4L7Range726Keys : erdos1011PriceS10A4L7Range726Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range726Domain 726 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range726Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range726Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range726 {R J : Nat}
    (hR : 726 ≤ R ∧ R < 727) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range726Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range726Keys erdos1011PriceS10A4L7Range726Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range726
