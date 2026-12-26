import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range918Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range918Table : List Erdos1011PriceWitness := [
  ⟨918, 2, 8, 6, 48⟩,
  ⟨918, 4, 8, 6, 48⟩,
  ⟨918, 16, 8, 4, 46⟩,
  ⟨918, 18, 8, 6, 80⟩,
  ⟨918, 20, 8, 6, 80⟩,
  ⟨918, 128, 8, 8, 48⟩,
  ⟨918, 130, 8, 8, 80⟩,
  ⟨918, 132, 8, 8, 80⟩,
  ⟨918, 144, 8, 8, 80⟩,
  ⟨918, 146, 6, 8, 96⟩,
  ⟨918, 148, 6, 8, 96⟩,
  ⟨918, 256, 8, 8, 48⟩,
  ⟨918, 258, 8, 8, 80⟩,
  ⟨918, 260, 8, 8, 80⟩,
  ⟨918, 272, 8, 8, 80⟩,
  ⟨918, 274, 6, 8, 96⟩,
  ⟨918, 276, 6, 8, 96⟩,
  ⟨918, 384, 6, 8, 76⟩,
  ⟨918, 386, 6, 8, 88⟩,
  ⟨918, 388, 6, 8, 88⟩,
  ⟨918, 400, 6, 8, 90⟩,
  ⟨918, 402, 6, 8, 90⟩,
  ⟨918, 404, 6, 8, 90⟩,
  ⟨918, 512, 8, 8, 48⟩,
  ⟨918, 514, 8, 8, 80⟩,
  ⟨918, 516, 8, 8, 80⟩,
  ⟨918, 528, 8, 8, 80⟩,
  ⟨918, 530, 6, 8, 96⟩,
  ⟨918, 532, 6, 8, 96⟩,
  ⟨918, 640, 6, 8, 76⟩,
  ⟨918, 642, 6, 8, 88⟩,
  ⟨918, 644, 6, 8, 88⟩,
  ⟨918, 656, 6, 8, 90⟩,
  ⟨918, 658, 6, 8, 90⟩,
  ⟨918, 660, 6, 8, 90⟩,
  ⟨918, 768, 6, 8, 76⟩,
  ⟨918, 770, 6, 8, 88⟩,
  ⟨918, 772, 6, 8, 88⟩,
  ⟨918, 784, 6, 8, 90⟩,
  ⟨918, 786, 6, 8, 90⟩,
  ⟨918, 788, 6, 8, 90⟩,
  ⟨918, 896, 4, 8, 82⟩,
  ⟨918, 898, 4, 8, 76⟩,
  ⟨918, 900, 4, 8, 76⟩,
  ⟨918, 912, 4, 8, 84⟩]

theorem erdos1011PriceS10A4L5Range918Keys : erdos1011PriceS10A4L5Range918Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range918Domain 918 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range918Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range918Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range918 {R J : Nat}
    (hR : 918 ≤ R ∧ R < 919) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range918Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range918Keys erdos1011PriceS10A4L5Range918Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range918
