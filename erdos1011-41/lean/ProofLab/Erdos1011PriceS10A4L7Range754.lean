import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range754Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range754Table : List Erdos1011PriceWitness := [
  ⟨754, 2, 8, 4, 46⟩,
  ⟨754, 16, 8, 6, 48⟩,
  ⟨754, 18, 6, 6, 74⟩,
  ⟨754, 32, 6, 8, 48⟩,
  ⟨754, 34, 6, 8, 74⟩,
  ⟨754, 64, 8, 6, 46⟩,
  ⟨754, 66, 6, 6, 76⟩,
  ⟨754, 80, 6, 6, 76⟩,
  ⟨754, 82, 6, 8, 90⟩,
  ⟨754, 128, 6, 8, 48⟩,
  ⟨754, 130, 6, 8, 74⟩,
  ⟨754, 144, 6, 8, 72⟩,
  ⟨754, 146, 6, 8, 86⟩,
  ⟨754, 160, 6, 8, 70⟩,
  ⟨754, 162, 6, 8, 84⟩,
  ⟨754, 192, 6, 8, 74⟩,
  ⟨754, 194, 6, 8, 88⟩,
  ⟨754, 208, 6, 8, 86⟩,
  ⟨754, 210, 6, 8, 88⟩,
  ⟨754, 512, 6, 8, 48⟩,
  ⟨754, 514, 6, 8, 74⟩,
  ⟨754, 528, 6, 8, 72⟩,
  ⟨754, 530, 6, 8, 86⟩,
  ⟨754, 544, 6, 8, 70⟩,
  ⟨754, 546, 6, 8, 84⟩,
  ⟨754, 576, 6, 8, 74⟩,
  ⟨754, 578, 6, 8, 88⟩,
  ⟨754, 592, 6, 8, 86⟩,
  ⟨754, 594, 6, 8, 88⟩,
  ⟨754, 640, 6, 8, 70⟩,
  ⟨754, 642, 6, 8, 84⟩,
  ⟨754, 656, 6, 8, 82⟩,
  ⟨754, 658, 6, 8, 84⟩,
  ⟨754, 672, 4, 8, 76⟩,
  ⟨754, 674, 4, 8, 78⟩,
  ⟨754, 704, 6, 8, 84⟩,
  ⟨754, 706, 6, 8, 86⟩,
  ⟨754, 720, 4, 8, 84⟩]

theorem erdos1011PriceS10A4L7Range754Keys : erdos1011PriceS10A4L7Range754Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range754Domain 754 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range754Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range754Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range754 {R J : Nat}
    (hR : 754 ≤ R ∧ R < 755) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range754Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range754Keys erdos1011PriceS10A4L7Range754Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range754
