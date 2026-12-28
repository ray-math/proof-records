import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range109Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range109Table : List Erdos1011PriceWitness := [
  ⟨109, 1, 8, 6, 40⟩,
  ⟨109, 4, 8, 8, 40⟩,
  ⟨109, 5, 8, 8, 64⟩,
  ⟨109, 8, 8, 8, 40⟩,
  ⟨109, 9, 8, 8, 64⟩,
  ⟨109, 32, 8, 8, 40⟩,
  ⟨109, 33, 8, 8, 64⟩,
  ⟨109, 36, 8, 8, 64⟩,
  ⟨109, 37, 8, 8, 72⟩,
  ⟨109, 40, 8, 8, 64⟩,
  ⟨109, 41, 8, 8, 72⟩,
  ⟨109, 64, 8, 8, 40⟩,
  ⟨109, 65, 8, 8, 64⟩,
  ⟨109, 68, 8, 8, 64⟩,
  ⟨109, 69, 8, 8, 72⟩,
  ⟨109, 72, 8, 8, 64⟩,
  ⟨109, 73, 8, 8, 72⟩,
  ⟨109, 96, 8, 8, 64⟩,
  ⟨109, 97, 8, 8, 72⟩,
  ⟨109, 100, 6, 8, 70⟩,
  ⟨109, 101, 6, 8, 64⟩,
  ⟨109, 104, 6, 8, 70⟩,
  ⟨109, 105, 6, 8, 64⟩,
  ⟨110, 2, 8, 8, 40⟩,
  ⟨110, 4, 8, 8, 40⟩,
  ⟨110, 8, 8, 8, 40⟩,
  ⟨110, 10, 8, 8, 64⟩,
  ⟨110, 32, 8, 8, 40⟩,
  ⟨110, 34, 8, 8, 64⟩,
  ⟨110, 36, 8, 8, 64⟩,
  ⟨110, 40, 8, 8, 64⟩,
  ⟨110, 42, 8, 8, 72⟩,
  ⟨110, 64, 8, 8, 40⟩,
  ⟨110, 66, 8, 8, 64⟩,
  ⟨110, 68, 8, 8, 64⟩,
  ⟨110, 72, 8, 8, 64⟩,
  ⟨110, 74, 8, 8, 72⟩,
  ⟨110, 96, 8, 8, 64⟩,
  ⟨110, 98, 8, 8, 72⟩,
  ⟨110, 100, 8, 8, 72⟩,
  ⟨110, 104, 8, 8, 72⟩,
  ⟨110, 106, 8, 8, 64⟩,
  ⟨111, 1, 8, 6, 48⟩,
  ⟨111, 2, 8, 8, 48⟩,
  ⟨111, 4, 8, 8, 48⟩,
  ⟨111, 5, 8, 8, 80⟩,
  ⟨111, 8, 8, 6, 48⟩,
  ⟨111, 9, 8, 8, 80⟩,
  ⟨111, 10, 8, 8, 80⟩,
  ⟨111, 32, 8, 8, 48⟩,
  ⟨111, 33, 8, 8, 80⟩,
  ⟨111, 34, 8, 8, 80⟩,
  ⟨111, 36, 8, 8, 80⟩,
  ⟨111, 37, 6, 8, 96⟩,
  ⟨111, 40, 8, 8, 80⟩,
  ⟨111, 41, 8, 8, 96⟩,
  ⟨111, 42, 6, 8, 96⟩,
  ⟨111, 64, 8, 8, 48⟩,
  ⟨111, 65, 8, 8, 80⟩,
  ⟨111, 66, 8, 8, 80⟩,
  ⟨111, 68, 8, 8, 80⟩,
  ⟨111, 69, 6, 8, 96⟩,
  ⟨111, 72, 8, 8, 80⟩,
  ⟨111, 73, 8, 8, 96⟩,
  ⟨111, 74, 6, 8, 96⟩,
  ⟨111, 96, 8, 8, 80⟩,
  ⟨111, 97, 6, 8, 96⟩,
  ⟨111, 98, 6, 8, 90⟩,
  ⟨111, 100, 6, 8, 90⟩,
  ⟨111, 101, 6, 8, 90⟩,
  ⟨111, 104, 6, 8, 96⟩,
  ⟨111, 105, 6, 8, 96⟩,
  ⟨111, 106, 6, 8, 90⟩,
  ⟨112, 16, 8, 8, 24⟩,
  ⟨112, 32, 8, 8, 24⟩,
  ⟨112, 48, 8, 8, 32⟩,
  ⟨112, 64, 8, 8, 24⟩,
  ⟨112, 80, 8, 8, 32⟩,
  ⟨112, 96, 8, 8, 32⟩,
  ⟨112, 112, 0, 8, 24⟩]

theorem erdos1011PriceS10A4L5Range109Keys : erdos1011PriceS10A4L5Range109Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range109Domain 109 4 := by decide +kernel

theorem erdos1011PriceS10A4L5Range109Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range109Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range109 {R J : Nat}
    (hR : 109 ≤ R ∧ R < 113) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range109Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range109Keys erdos1011PriceS10A4L5Range109Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range109
