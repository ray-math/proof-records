import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range125Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range125Table : List Erdos1011PriceWitness := [
  ⟨125, 1, 8, 6, 48⟩,
  ⟨125, 4, 8, 6, 48⟩,
  ⟨125, 5, 8, 8, 80⟩,
  ⟨125, 8, 8, 8, 48⟩,
  ⟨125, 9, 8, 8, 80⟩,
  ⟨125, 16, 8, 8, 48⟩,
  ⟨125, 20, 8, 8, 80⟩,
  ⟨125, 32, 8, 8, 48⟩,
  ⟨125, 33, 8, 8, 80⟩,
  ⟨125, 36, 8, 8, 80⟩,
  ⟨125, 37, 8, 8, 96⟩,
  ⟨125, 40, 8, 8, 80⟩,
  ⟨125, 41, 6, 8, 96⟩,
  ⟨125, 48, 8, 8, 80⟩,
  ⟨125, 52, 6, 8, 96⟩,
  ⟨125, 64, 8, 8, 48⟩,
  ⟨125, 65, 8, 8, 80⟩,
  ⟨125, 68, 8, 8, 80⟩,
  ⟨125, 69, 8, 8, 96⟩,
  ⟨125, 72, 8, 8, 80⟩,
  ⟨125, 73, 6, 8, 96⟩,
  ⟨125, 80, 8, 8, 80⟩,
  ⟨125, 84, 6, 8, 96⟩,
  ⟨125, 96, 8, 8, 80⟩,
  ⟨125, 97, 6, 8, 96⟩,
  ⟨125, 100, 6, 8, 96⟩,
  ⟨125, 101, 6, 8, 96⟩,
  ⟨125, 104, 6, 8, 90⟩,
  ⟨125, 105, 6, 8, 90⟩,
  ⟨125, 112, 6, 8, 90⟩,
  ⟨125, 116, 6, 8, 90⟩,
  ⟨126, 2, 8, 6, 48⟩,
  ⟨126, 4, 8, 8, 48⟩,
  ⟨126, 8, 8, 8, 48⟩,
  ⟨126, 10, 8, 8, 80⟩,
  ⟨126, 16, 8, 6, 48⟩,
  ⟨126, 18, 8, 8, 80⟩,
  ⟨126, 20, 8, 8, 80⟩,
  ⟨126, 32, 8, 8, 48⟩,
  ⟨126, 34, 8, 8, 80⟩,
  ⟨126, 36, 8, 8, 80⟩,
  ⟨126, 40, 8, 8, 80⟩,
  ⟨126, 42, 6, 8, 96⟩,
  ⟨126, 48, 8, 8, 80⟩,
  ⟨126, 50, 8, 8, 96⟩,
  ⟨126, 52, 6, 8, 96⟩,
  ⟨126, 64, 8, 8, 48⟩,
  ⟨126, 66, 8, 8, 80⟩,
  ⟨126, 68, 8, 8, 80⟩,
  ⟨126, 72, 8, 8, 80⟩,
  ⟨126, 74, 6, 8, 96⟩,
  ⟨126, 80, 8, 8, 80⟩,
  ⟨126, 82, 8, 8, 96⟩,
  ⟨126, 84, 6, 8, 96⟩,
  ⟨126, 96, 8, 8, 80⟩,
  ⟨126, 98, 6, 8, 96⟩,
  ⟨126, 100, 6, 8, 90⟩,
  ⟨126, 104, 6, 8, 90⟩,
  ⟨126, 106, 6, 8, 90⟩,
  ⟨126, 112, 6, 8, 96⟩,
  ⟨126, 114, 6, 8, 96⟩,
  ⟨126, 116, 6, 8, 90⟩]

theorem erdos1011PriceS10A4L5Range125Keys : erdos1011PriceS10A4L5Range125Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range125Domain 125 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range125Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range125Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range125 {R J : Nat}
    (hR : 125 ≤ R ∧ R < 127) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range125Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range125Keys erdos1011PriceS10A4L5Range125Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range125
