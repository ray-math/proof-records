import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range629Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range629Table : List Erdos1011PriceWitness := [
  ⟨629, 1, 8, 6, 48⟩,
  ⟨629, 4, 8, 4, 46⟩,
  ⟨629, 5, 8, 6, 80⟩,
  ⟨629, 16, 8, 6, 48⟩,
  ⟨629, 17, 8, 8, 80⟩,
  ⟨629, 20, 8, 6, 80⟩,
  ⟨629, 21, 8, 8, 96⟩,
  ⟨629, 32, 8, 8, 48⟩,
  ⟨629, 33, 8, 8, 80⟩,
  ⟨629, 36, 8, 8, 80⟩,
  ⟨629, 37, 6, 8, 96⟩,
  ⟨629, 64, 8, 8, 48⟩,
  ⟨629, 68, 8, 8, 80⟩,
  ⟨629, 80, 8, 8, 80⟩,
  ⟨629, 84, 6, 8, 96⟩,
  ⟨629, 512, 8, 8, 48⟩,
  ⟨629, 513, 8, 8, 80⟩,
  ⟨629, 516, 8, 8, 80⟩,
  ⟨629, 517, 6, 8, 96⟩,
  ⟨629, 528, 8, 8, 80⟩,
  ⟨629, 529, 6, 8, 94⟩,
  ⟨629, 532, 6, 8, 96⟩,
  ⟨629, 533, 6, 8, 96⟩,
  ⟨629, 544, 6, 8, 76⟩,
  ⟨629, 545, 6, 8, 88⟩,
  ⟨629, 548, 6, 8, 90⟩,
  ⟨629, 549, 6, 8, 90⟩,
  ⟨629, 576, 6, 8, 76⟩,
  ⟨629, 580, 6, 8, 90⟩,
  ⟨629, 592, 6, 8, 88⟩,
  ⟨629, 596, 6, 8, 90⟩,
  ⟨630, 2, 8, 6, 48⟩,
  ⟨630, 4, 8, 6, 48⟩,
  ⟨630, 16, 8, 6, 48⟩,
  ⟨630, 18, 8, 8, 80⟩,
  ⟨630, 20, 8, 8, 80⟩,
  ⟨630, 32, 8, 8, 48⟩,
  ⟨630, 34, 6, 8, 78⟩,
  ⟨630, 36, 6, 8, 78⟩,
  ⟨630, 64, 8, 6, 48⟩,
  ⟨630, 66, 8, 8, 80⟩,
  ⟨630, 68, 8, 8, 80⟩,
  ⟨630, 80, 8, 8, 80⟩,
  ⟨630, 82, 6, 8, 96⟩,
  ⟨630, 84, 6, 8, 96⟩,
  ⟨630, 512, 8, 8, 48⟩,
  ⟨630, 514, 6, 8, 78⟩,
  ⟨630, 516, 6, 8, 78⟩,
  ⟨630, 528, 6, 8, 78⟩,
  ⟨630, 530, 6, 8, 90⟩,
  ⟨630, 532, 6, 8, 90⟩,
  ⟨630, 544, 6, 8, 72⟩,
  ⟨630, 546, 6, 8, 84⟩,
  ⟨630, 548, 6, 8, 84⟩,
  ⟨630, 576, 6, 8, 78⟩,
  ⟨630, 578, 6, 8, 90⟩,
  ⟨630, 580, 6, 8, 90⟩,
  ⟨630, 592, 6, 8, 90⟩,
  ⟨630, 594, 6, 8, 90⟩,
  ⟨630, 596, 6, 8, 90⟩]

theorem erdos1011PriceS10A4L7Range629Keys : erdos1011PriceS10A4L7Range629Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range629Domain 629 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range629Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range629Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range629 {R J : Nat}
    (hR : 629 ≤ R ∧ R < 631) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range629Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range629Keys erdos1011PriceS10A4L7Range629Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range629
