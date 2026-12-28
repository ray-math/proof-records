import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range630Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range630Table : List Erdos1011PriceWitness := [
  ⟨630, 2, 8, 6, 48⟩,
  ⟨630, 4, 8, 6, 48⟩,
  ⟨630, 16, 8, 4, 46⟩,
  ⟨630, 18, 8, 6, 80⟩,
  ⟨630, 20, 8, 6, 80⟩,
  ⟨630, 32, 8, 8, 48⟩,
  ⟨630, 34, 8, 8, 80⟩,
  ⟨630, 36, 8, 8, 80⟩,
  ⟨630, 48, 8, 8, 80⟩,
  ⟨630, 50, 6, 8, 96⟩,
  ⟨630, 52, 6, 8, 96⟩,
  ⟨630, 64, 8, 8, 48⟩,
  ⟨630, 66, 8, 8, 80⟩,
  ⟨630, 68, 8, 8, 80⟩,
  ⟨630, 80, 8, 8, 80⟩,
  ⟨630, 82, 6, 8, 96⟩,
  ⟨630, 84, 6, 8, 96⟩,
  ⟨630, 96, 6, 8, 76⟩,
  ⟨630, 98, 6, 8, 88⟩,
  ⟨630, 100, 6, 8, 88⟩,
  ⟨630, 112, 6, 8, 90⟩,
  ⟨630, 114, 6, 8, 90⟩,
  ⟨630, 116, 6, 8, 90⟩,
  ⟨630, 512, 8, 8, 48⟩,
  ⟨630, 514, 8, 8, 80⟩,
  ⟨630, 516, 8, 8, 80⟩,
  ⟨630, 528, 8, 8, 80⟩,
  ⟨630, 530, 6, 8, 96⟩,
  ⟨630, 532, 6, 8, 96⟩,
  ⟨630, 544, 6, 8, 76⟩,
  ⟨630, 546, 6, 8, 88⟩,
  ⟨630, 548, 6, 8, 88⟩,
  ⟨630, 560, 6, 8, 90⟩,
  ⟨630, 562, 6, 8, 90⟩,
  ⟨630, 564, 6, 8, 90⟩,
  ⟨630, 576, 6, 8, 76⟩,
  ⟨630, 578, 6, 8, 88⟩,
  ⟨630, 580, 6, 8, 88⟩,
  ⟨630, 592, 6, 8, 90⟩,
  ⟨630, 594, 6, 8, 90⟩,
  ⟨630, 596, 6, 8, 90⟩,
  ⟨630, 608, 4, 8, 82⟩,
  ⟨630, 610, 4, 8, 76⟩,
  ⟨630, 612, 4, 8, 76⟩,
  ⟨630, 624, 4, 8, 84⟩]

theorem erdos1011PriceS10A4L5Range630Keys : erdos1011PriceS10A4L5Range630Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range630Domain 630 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range630Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range630Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range630 {R J : Nat}
    (hR : 630 ≤ R ∧ R < 631) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range630Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range630Keys erdos1011PriceS10A4L5Range630Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range630
