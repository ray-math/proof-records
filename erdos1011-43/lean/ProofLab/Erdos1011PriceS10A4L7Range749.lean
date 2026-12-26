import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range749Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range749Table : List Erdos1011PriceWitness := [
  ⟨749, 1, 6, 4, 48⟩,
  ⟨749, 4, 6, 4, 48⟩,
  ⟨749, 5, 6, 6, 80⟩,
  ⟨749, 8, 6, 4, 48⟩,
  ⟨749, 9, 6, 6, 78⟩,
  ⟨749, 32, 6, 4, 48⟩,
  ⟨749, 33, 6, 6, 78⟩,
  ⟨749, 36, 6, 6, 78⟩,
  ⟨749, 37, 6, 6, 100⟩,
  ⟨749, 40, 6, 6, 80⟩,
  ⟨749, 41, 6, 6, 100⟩,
  ⟨749, 64, 6, 6, 48⟩,
  ⟨749, 68, 6, 6, 80⟩,
  ⟨749, 72, 6, 6, 80⟩,
  ⟨749, 128, 6, 6, 48⟩,
  ⟨749, 129, 6, 6, 80⟩,
  ⟨749, 132, 6, 6, 80⟩,
  ⟨749, 133, 4, 8, 96⟩,
  ⟨749, 136, 6, 6, 80⟩,
  ⟨749, 137, 4, 8, 96⟩,
  ⟨749, 160, 6, 6, 80⟩,
  ⟨749, 161, 4, 8, 96⟩,
  ⟨749, 164, 4, 8, 96⟩,
  ⟨749, 165, 4, 8, 102⟩,
  ⟨749, 168, 4, 8, 96⟩,
  ⟨749, 169, 4, 8, 102⟩,
  ⟨749, 192, 4, 8, 74⟩,
  ⟨749, 196, 4, 8, 88⟩,
  ⟨749, 200, 4, 8, 88⟩,
  ⟨749, 512, 6, 6, 48⟩,
  ⟨749, 513, 6, 6, 80⟩,
  ⟨749, 516, 6, 6, 80⟩,
  ⟨749, 517, 4, 8, 96⟩,
  ⟨749, 520, 6, 6, 80⟩,
  ⟨749, 521, 4, 8, 96⟩,
  ⟨749, 544, 6, 6, 80⟩,
  ⟨749, 545, 4, 8, 96⟩,
  ⟨749, 548, 4, 8, 96⟩,
  ⟨749, 549, 4, 8, 102⟩,
  ⟨749, 552, 4, 8, 96⟩,
  ⟨749, 553, 4, 8, 102⟩,
  ⟨749, 576, 4, 8, 74⟩,
  ⟨749, 580, 4, 8, 88⟩,
  ⟨749, 584, 4, 8, 88⟩,
  ⟨749, 640, 4, 8, 74⟩,
  ⟨749, 641, 4, 8, 88⟩,
  ⟨749, 644, 4, 8, 88⟩,
  ⟨749, 645, 4, 8, 94⟩,
  ⟨749, 648, 4, 8, 88⟩,
  ⟨749, 649, 4, 8, 94⟩,
  ⟨749, 672, 4, 8, 88⟩,
  ⟨749, 673, 4, 8, 94⟩,
  ⟨749, 676, 4, 8, 94⟩,
  ⟨749, 680, 4, 8, 94⟩,
  ⟨749, 704, 4, 8, 80⟩,
  ⟨749, 708, 3, 8, 85⟩,
  ⟨749, 712, 3, 8, 85⟩]

theorem erdos1011PriceS10A4L7Range749Keys : erdos1011PriceS10A4L7Range749Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range749Domain 749 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range749Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range749Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range749 {R J : Nat}
    (hR : 749 ≤ R ∧ R < 750) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range749Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range749Keys erdos1011PriceS10A4L7Range749Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range749
