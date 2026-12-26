import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range408Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range408Table : List Erdos1011PriceWitness := [
  ⟨408, 8, 8, 8, 32⟩,
  ⟨408, 16, 8, 8, 32⟩,
  ⟨408, 128, 8, 8, 32⟩,
  ⟨408, 136, 8, 8, 48⟩,
  ⟨408, 144, 8, 8, 48⟩,
  ⟨408, 256, 8, 8, 32⟩,
  ⟨408, 264, 8, 8, 48⟩,
  ⟨408, 272, 8, 8, 48⟩,
  ⟨408, 384, 8, 8, 48⟩,
  ⟨408, 392, 8, 8, 48⟩,
  ⟨408, 400, 8, 8, 48⟩,
  ⟨409, 1, 8, 8, 40⟩,
  ⟨409, 8, 8, 8, 40⟩,
  ⟨409, 9, 8, 8, 64⟩,
  ⟨409, 16, 8, 8, 40⟩,
  ⟨409, 128, 8, 8, 40⟩,
  ⟨409, 129, 8, 8, 64⟩,
  ⟨409, 136, 8, 8, 64⟩,
  ⟨409, 137, 8, 8, 72⟩,
  ⟨409, 144, 8, 8, 64⟩,
  ⟨409, 256, 8, 8, 40⟩,
  ⟨409, 257, 8, 8, 64⟩,
  ⟨409, 264, 8, 8, 64⟩,
  ⟨409, 265, 8, 8, 72⟩,
  ⟨409, 272, 8, 8, 64⟩,
  ⟨409, 384, 8, 8, 64⟩,
  ⟨409, 385, 8, 8, 72⟩,
  ⟨409, 392, 8, 8, 72⟩,
  ⟨409, 393, 8, 8, 64⟩,
  ⟨409, 400, 8, 8, 72⟩,
  ⟨410, 2, 8, 6, 40⟩,
  ⟨410, 8, 8, 8, 40⟩,
  ⟨410, 10, 8, 8, 64⟩,
  ⟨410, 16, 8, 8, 40⟩,
  ⟨410, 18, 8, 8, 64⟩,
  ⟨410, 128, 8, 8, 40⟩,
  ⟨410, 130, 8, 8, 64⟩,
  ⟨410, 136, 8, 8, 64⟩,
  ⟨410, 138, 8, 8, 72⟩,
  ⟨410, 144, 8, 8, 64⟩,
  ⟨410, 146, 8, 8, 72⟩,
  ⟨410, 256, 8, 8, 40⟩,
  ⟨410, 258, 8, 8, 64⟩,
  ⟨410, 264, 8, 8, 64⟩,
  ⟨410, 266, 8, 8, 72⟩,
  ⟨410, 272, 8, 8, 64⟩,
  ⟨410, 274, 8, 8, 72⟩,
  ⟨410, 384, 8, 8, 64⟩,
  ⟨410, 386, 8, 8, 72⟩,
  ⟨410, 392, 6, 8, 70⟩,
  ⟨410, 394, 6, 8, 64⟩,
  ⟨410, 400, 6, 8, 70⟩,
  ⟨410, 402, 6, 8, 64⟩]

theorem erdos1011PriceS10A4L5Range408Keys : erdos1011PriceS10A4L5Range408Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range408Domain 408 3 := by decide +kernel

theorem erdos1011PriceS10A4L5Range408Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range408Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range408 {R J : Nat}
    (hR : 408 ≤ R ∧ R < 411) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range408Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range408Keys erdos1011PriceS10A4L5Range408Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range408
