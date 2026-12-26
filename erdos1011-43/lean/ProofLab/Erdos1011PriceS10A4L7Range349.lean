import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range349Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range349Table : List Erdos1011PriceWitness := [
  ⟨349, 1, 8, 6, 48⟩,
  ⟨349, 4, 8, 6, 48⟩,
  ⟨349, 5, 8, 8, 80⟩,
  ⟨349, 8, 8, 8, 48⟩,
  ⟨349, 9, 6, 8, 78⟩,
  ⟨349, 16, 8, 6, 48⟩,
  ⟨349, 17, 8, 8, 80⟩,
  ⟨349, 20, 8, 8, 80⟩,
  ⟨349, 21, 6, 8, 96⟩,
  ⟨349, 64, 8, 6, 48⟩,
  ⟨349, 68, 8, 8, 80⟩,
  ⟨349, 72, 6, 8, 78⟩,
  ⟨349, 80, 8, 8, 80⟩,
  ⟨349, 84, 6, 8, 96⟩,
  ⟨349, 256, 8, 8, 48⟩,
  ⟨349, 257, 6, 8, 78⟩,
  ⟨349, 260, 6, 8, 78⟩,
  ⟨349, 261, 6, 8, 90⟩,
  ⟨349, 264, 6, 8, 72⟩,
  ⟨349, 265, 6, 8, 84⟩,
  ⟨349, 272, 6, 8, 78⟩,
  ⟨349, 273, 6, 8, 90⟩,
  ⟨349, 276, 6, 8, 90⟩,
  ⟨349, 277, 6, 8, 90⟩,
  ⟨349, 320, 6, 8, 78⟩,
  ⟨349, 324, 6, 8, 90⟩,
  ⟨349, 328, 6, 8, 84⟩,
  ⟨349, 336, 6, 8, 90⟩,
  ⟨349, 340, 6, 8, 90⟩,
  ⟨350, 2, 8, 6, 48⟩,
  ⟨350, 4, 8, 8, 48⟩,
  ⟨350, 8, 8, 8, 48⟩,
  ⟨350, 10, 8, 8, 80⟩,
  ⟨350, 16, 8, 6, 48⟩,
  ⟨350, 18, 8, 8, 80⟩,
  ⟨350, 20, 8, 8, 80⟩,
  ⟨350, 64, 8, 4, 46⟩,
  ⟨350, 66, 8, 6, 80⟩,
  ⟨350, 68, 8, 8, 80⟩,
  ⟨350, 72, 8, 8, 80⟩,
  ⟨350, 74, 6, 8, 96⟩,
  ⟨350, 80, 8, 6, 80⟩,
  ⟨350, 82, 8, 8, 96⟩,
  ⟨350, 84, 6, 8, 96⟩,
  ⟨350, 256, 8, 8, 48⟩,
  ⟨350, 258, 8, 8, 80⟩,
  ⟨350, 260, 6, 8, 76⟩,
  ⟨350, 264, 6, 8, 76⟩,
  ⟨350, 266, 6, 8, 88⟩,
  ⟨350, 272, 8, 8, 80⟩,
  ⟨350, 274, 6, 8, 94⟩,
  ⟨350, 276, 6, 8, 88⟩,
  ⟨350, 320, 8, 8, 80⟩,
  ⟨350, 322, 6, 8, 96⟩,
  ⟨350, 324, 6, 8, 90⟩,
  ⟨350, 328, 6, 8, 90⟩,
  ⟨350, 330, 6, 8, 90⟩,
  ⟨350, 336, 6, 8, 96⟩,
  ⟨350, 338, 6, 8, 96⟩,
  ⟨350, 340, 6, 8, 90⟩]

theorem erdos1011PriceS10A4L7Range349Keys : erdos1011PriceS10A4L7Range349Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range349Domain 349 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range349Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range349Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range349 {R J : Nat}
    (hR : 349 ≤ R ∧ R < 351) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range349Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range349Keys erdos1011PriceS10A4L7Range349Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range349
