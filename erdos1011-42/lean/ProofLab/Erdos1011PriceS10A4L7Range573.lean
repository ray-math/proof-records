import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range573Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range573Table : List Erdos1011PriceWitness := [
  ⟨573, 1, 8, 4, 46⟩,
  ⟨573, 4, 8, 6, 48⟩,
  ⟨573, 5, 8, 6, 80⟩,
  ⟨573, 8, 8, 8, 48⟩,
  ⟨573, 9, 8, 8, 80⟩,
  ⟨573, 16, 8, 8, 48⟩,
  ⟨573, 17, 8, 8, 80⟩,
  ⟨573, 20, 8, 8, 80⟩,
  ⟨573, 21, 6, 8, 96⟩,
  ⟨573, 32, 8, 6, 48⟩,
  ⟨573, 33, 8, 6, 80⟩,
  ⟨573, 36, 8, 8, 80⟩,
  ⟨573, 37, 8, 8, 96⟩,
  ⟨573, 40, 8, 8, 80⟩,
  ⟨573, 41, 6, 8, 96⟩,
  ⟨573, 512, 8, 8, 48⟩,
  ⟨573, 513, 8, 8, 80⟩,
  ⟨573, 516, 8, 8, 80⟩,
  ⟨573, 517, 6, 8, 96⟩,
  ⟨573, 520, 6, 8, 76⟩,
  ⟨573, 521, 6, 8, 90⟩,
  ⟨573, 528, 6, 8, 76⟩,
  ⟨573, 529, 6, 8, 90⟩,
  ⟨573, 532, 6, 8, 88⟩,
  ⟨573, 533, 6, 8, 90⟩,
  ⟨573, 544, 8, 8, 80⟩,
  ⟨573, 545, 6, 8, 96⟩,
  ⟨573, 548, 6, 8, 94⟩,
  ⟨573, 549, 6, 8, 96⟩,
  ⟨573, 552, 6, 8, 88⟩,
  ⟨573, 553, 6, 8, 90⟩,
  ⟨574, 2, 8, 6, 48⟩,
  ⟨574, 4, 8, 8, 48⟩,
  ⟨574, 8, 8, 8, 48⟩,
  ⟨574, 10, 6, 8, 78⟩,
  ⟨574, 16, 8, 8, 48⟩,
  ⟨574, 18, 6, 8, 78⟩,
  ⟨574, 20, 6, 8, 76⟩,
  ⟨574, 32, 8, 6, 48⟩,
  ⟨574, 34, 6, 8, 80⟩,
  ⟨574, 36, 6, 8, 78⟩,
  ⟨574, 40, 6, 8, 78⟩,
  ⟨574, 42, 6, 8, 90⟩,
  ⟨574, 512, 8, 8, 48⟩,
  ⟨574, 514, 6, 8, 78⟩,
  ⟨574, 516, 6, 8, 76⟩,
  ⟨574, 520, 6, 8, 76⟩,
  ⟨574, 522, 6, 8, 88⟩,
  ⟨574, 528, 6, 8, 76⟩,
  ⟨574, 530, 6, 8, 88⟩,
  ⟨574, 532, 6, 8, 86⟩,
  ⟨574, 544, 6, 8, 78⟩,
  ⟨574, 546, 6, 8, 90⟩,
  ⟨574, 548, 6, 8, 88⟩,
  ⟨574, 552, 6, 8, 88⟩,
  ⟨574, 554, 6, 8, 88⟩]

theorem erdos1011PriceS10A4L7Range573Keys : erdos1011PriceS10A4L7Range573Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range573Domain 573 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range573Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range573Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range573 {R J : Nat}
    (hR : 573 ≤ R ∧ R < 575) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range573Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range573Keys erdos1011PriceS10A4L7Range573Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range573
