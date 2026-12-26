import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range349Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range349Table : List Erdos1011PriceWitness := [
  ⟨349, 1, 8, 6, 48⟩,
  ⟨349, 4, 8, 6, 48⟩,
  ⟨349, 5, 8, 8, 80⟩,
  ⟨349, 8, 8, 8, 48⟩,
  ⟨349, 9, 8, 8, 80⟩,
  ⟨349, 16, 8, 8, 48⟩,
  ⟨349, 20, 8, 8, 80⟩,
  ⟨349, 64, 8, 8, 48⟩,
  ⟨349, 65, 8, 8, 80⟩,
  ⟨349, 68, 8, 8, 80⟩,
  ⟨349, 69, 8, 8, 96⟩,
  ⟨349, 72, 8, 8, 80⟩,
  ⟨349, 73, 6, 8, 96⟩,
  ⟨349, 80, 8, 8, 80⟩,
  ⟨349, 84, 6, 8, 96⟩,
  ⟨349, 256, 8, 8, 48⟩,
  ⟨349, 257, 8, 8, 80⟩,
  ⟨349, 260, 8, 8, 80⟩,
  ⟨349, 261, 8, 8, 96⟩,
  ⟨349, 264, 8, 8, 80⟩,
  ⟨349, 265, 6, 8, 96⟩,
  ⟨349, 272, 8, 8, 80⟩,
  ⟨349, 276, 6, 8, 96⟩,
  ⟨349, 320, 8, 8, 80⟩,
  ⟨349, 321, 6, 8, 96⟩,
  ⟨349, 324, 6, 8, 96⟩,
  ⟨349, 325, 6, 8, 96⟩,
  ⟨349, 328, 6, 8, 90⟩,
  ⟨349, 329, 6, 8, 90⟩,
  ⟨349, 336, 6, 8, 90⟩,
  ⟨349, 340, 6, 8, 90⟩,
  ⟨350, 2, 8, 6, 48⟩,
  ⟨350, 4, 8, 8, 48⟩,
  ⟨350, 8, 8, 8, 48⟩,
  ⟨350, 10, 8, 8, 80⟩,
  ⟨350, 16, 8, 6, 48⟩,
  ⟨350, 18, 8, 8, 80⟩,
  ⟨350, 20, 8, 8, 80⟩,
  ⟨350, 64, 8, 8, 48⟩,
  ⟨350, 66, 8, 8, 80⟩,
  ⟨350, 68, 8, 8, 80⟩,
  ⟨350, 72, 8, 8, 80⟩,
  ⟨350, 74, 6, 8, 96⟩,
  ⟨350, 80, 8, 8, 80⟩,
  ⟨350, 82, 8, 8, 96⟩,
  ⟨350, 84, 6, 8, 96⟩,
  ⟨350, 256, 8, 8, 48⟩,
  ⟨350, 258, 8, 8, 80⟩,
  ⟨350, 260, 8, 8, 80⟩,
  ⟨350, 264, 8, 8, 80⟩,
  ⟨350, 266, 6, 8, 96⟩,
  ⟨350, 272, 8, 8, 80⟩,
  ⟨350, 274, 8, 8, 96⟩,
  ⟨350, 276, 6, 8, 96⟩,
  ⟨350, 320, 8, 8, 80⟩,
  ⟨350, 322, 6, 8, 96⟩,
  ⟨350, 324, 6, 8, 90⟩,
  ⟨350, 328, 6, 8, 90⟩,
  ⟨350, 330, 6, 8, 90⟩,
  ⟨350, 336, 6, 8, 96⟩,
  ⟨350, 338, 6, 8, 96⟩,
  ⟨350, 340, 6, 8, 90⟩]

theorem erdos1011PriceS10A4L5Range349Keys : erdos1011PriceS10A4L5Range349Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range349Domain 349 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range349Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range349Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range349 {R J : Nat}
    (hR : 349 ≤ R ∧ R < 351) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range349Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range349Keys erdos1011PriceS10A4L5Range349Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range349
