import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range401Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range401Table : List Erdos1011PriceWitness := [
  ⟨401, 1, 8, 8, 32⟩,
  ⟨401, 16, 8, 8, 32⟩,
  ⟨401, 128, 8, 8, 32⟩,
  ⟨401, 129, 8, 8, 48⟩,
  ⟨401, 144, 8, 8, 48⟩,
  ⟨401, 256, 8, 8, 32⟩,
  ⟨401, 257, 8, 8, 48⟩,
  ⟨401, 272, 8, 8, 48⟩,
  ⟨401, 384, 8, 8, 48⟩,
  ⟨401, 385, 8, 8, 48⟩,
  ⟨401, 400, 8, 8, 48⟩,
  ⟨402, 2, 8, 8, 32⟩,
  ⟨402, 16, 8, 8, 32⟩,
  ⟨402, 18, 8, 8, 48⟩,
  ⟨402, 128, 8, 8, 32⟩,
  ⟨402, 130, 8, 8, 48⟩,
  ⟨402, 144, 8, 8, 48⟩,
  ⟨402, 146, 8, 8, 48⟩,
  ⟨402, 256, 8, 8, 32⟩,
  ⟨402, 258, 8, 8, 48⟩,
  ⟨402, 272, 8, 8, 48⟩,
  ⟨402, 274, 8, 8, 48⟩,
  ⟨402, 384, 8, 8, 48⟩,
  ⟨402, 386, 8, 8, 48⟩,
  ⟨402, 400, 8, 8, 48⟩,
  ⟨402, 402, 0, 8, 32⟩,
  ⟨403, 1, 8, 8, 40⟩,
  ⟨403, 2, 8, 8, 40⟩,
  ⟨403, 16, 8, 8, 40⟩,
  ⟨403, 18, 8, 8, 64⟩,
  ⟨403, 128, 8, 8, 40⟩,
  ⟨403, 129, 8, 8, 64⟩,
  ⟨403, 130, 8, 8, 64⟩,
  ⟨403, 144, 8, 8, 64⟩,
  ⟨403, 146, 8, 8, 72⟩,
  ⟨403, 256, 8, 8, 40⟩,
  ⟨403, 257, 8, 8, 64⟩,
  ⟨403, 258, 8, 8, 64⟩,
  ⟨403, 272, 8, 8, 64⟩,
  ⟨403, 274, 8, 8, 72⟩,
  ⟨403, 384, 8, 8, 64⟩,
  ⟨403, 385, 8, 8, 72⟩,
  ⟨403, 386, 8, 8, 72⟩,
  ⟨403, 400, 8, 8, 72⟩,
  ⟨403, 402, 8, 8, 64⟩,
  ⟨404, 4, 8, 8, 32⟩,
  ⟨404, 16, 8, 8, 32⟩,
  ⟨404, 20, 8, 8, 48⟩,
  ⟨404, 128, 8, 8, 32⟩,
  ⟨404, 132, 8, 8, 48⟩,
  ⟨404, 144, 8, 8, 48⟩,
  ⟨404, 148, 8, 8, 48⟩,
  ⟨404, 256, 8, 8, 32⟩,
  ⟨404, 260, 8, 8, 48⟩,
  ⟨404, 272, 8, 8, 48⟩,
  ⟨404, 276, 8, 8, 48⟩,
  ⟨404, 384, 8, 8, 48⟩,
  ⟨404, 388, 8, 8, 48⟩,
  ⟨404, 400, 8, 8, 48⟩,
  ⟨404, 404, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L5Range401Keys : erdos1011PriceS10A4L5Range401Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range401Domain 401 4 := by decide +kernel

theorem erdos1011PriceS10A4L5Range401Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range401Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range401 {R J : Nat}
    (hR : 401 ≤ R ∧ R < 405) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range401Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range401Keys erdos1011PriceS10A4L5Range401Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range401
