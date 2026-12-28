import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range202Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range202Table : List Erdos1011PriceWitness := [
  ⟨202, 2, 8, 8, 32⟩,
  ⟨202, 8, 8, 8, 32⟩,
  ⟨202, 10, 8, 8, 48⟩,
  ⟨202, 64, 8, 8, 32⟩,
  ⟨202, 66, 8, 8, 48⟩,
  ⟨202, 72, 8, 8, 48⟩,
  ⟨202, 74, 8, 8, 48⟩,
  ⟨202, 128, 8, 8, 32⟩,
  ⟨202, 130, 8, 8, 48⟩,
  ⟨202, 136, 8, 8, 48⟩,
  ⟨202, 138, 8, 8, 48⟩,
  ⟨202, 192, 8, 8, 48⟩,
  ⟨202, 194, 8, 8, 48⟩,
  ⟨202, 200, 8, 8, 48⟩,
  ⟨202, 202, 0, 8, 32⟩,
  ⟨203, 1, 8, 8, 40⟩,
  ⟨203, 2, 8, 8, 40⟩,
  ⟨203, 8, 8, 6, 40⟩,
  ⟨203, 9, 8, 8, 64⟩,
  ⟨203, 10, 8, 8, 64⟩,
  ⟨203, 64, 8, 8, 40⟩,
  ⟨203, 65, 8, 8, 64⟩,
  ⟨203, 66, 8, 8, 64⟩,
  ⟨203, 72, 8, 8, 64⟩,
  ⟨203, 73, 8, 8, 72⟩,
  ⟨203, 74, 8, 8, 72⟩,
  ⟨203, 128, 8, 8, 40⟩,
  ⟨203, 129, 8, 8, 64⟩,
  ⟨203, 130, 8, 8, 64⟩,
  ⟨203, 136, 8, 8, 64⟩,
  ⟨203, 137, 8, 8, 72⟩,
  ⟨203, 138, 8, 8, 72⟩,
  ⟨203, 192, 8, 8, 64⟩,
  ⟨203, 193, 6, 8, 70⟩,
  ⟨203, 194, 6, 8, 70⟩,
  ⟨203, 200, 8, 8, 72⟩,
  ⟨203, 201, 6, 8, 64⟩,
  ⟨203, 202, 6, 8, 64⟩,
  ⟨204, 4, 8, 8, 32⟩,
  ⟨204, 8, 8, 8, 32⟩,
  ⟨204, 64, 8, 8, 32⟩,
  ⟨204, 68, 8, 8, 48⟩,
  ⟨204, 72, 8, 8, 48⟩,
  ⟨204, 128, 8, 8, 32⟩,
  ⟨204, 132, 8, 8, 48⟩,
  ⟨204, 136, 8, 8, 48⟩,
  ⟨204, 192, 8, 8, 48⟩,
  ⟨204, 196, 8, 8, 48⟩,
  ⟨204, 200, 8, 8, 48⟩,
  ⟨205, 1, 8, 6, 40⟩,
  ⟨205, 4, 8, 8, 40⟩,
  ⟨205, 5, 8, 8, 64⟩,
  ⟨205, 8, 8, 8, 40⟩,
  ⟨205, 9, 8, 8, 64⟩,
  ⟨205, 64, 8, 8, 40⟩,
  ⟨205, 65, 8, 8, 64⟩,
  ⟨205, 68, 8, 8, 64⟩,
  ⟨205, 69, 8, 8, 72⟩,
  ⟨205, 72, 8, 8, 64⟩,
  ⟨205, 73, 8, 8, 72⟩,
  ⟨205, 128, 8, 8, 40⟩,
  ⟨205, 129, 8, 8, 64⟩,
  ⟨205, 132, 8, 8, 64⟩,
  ⟨205, 133, 8, 8, 72⟩,
  ⟨205, 136, 8, 8, 64⟩,
  ⟨205, 137, 8, 8, 72⟩,
  ⟨205, 192, 8, 8, 64⟩,
  ⟨205, 193, 8, 8, 72⟩,
  ⟨205, 196, 6, 8, 70⟩,
  ⟨205, 197, 6, 8, 64⟩,
  ⟨205, 200, 6, 8, 70⟩,
  ⟨205, 201, 6, 8, 64⟩]

theorem erdos1011PriceS10A4L5Range202Keys : erdos1011PriceS10A4L5Range202Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range202Domain 202 4 := by decide +kernel

theorem erdos1011PriceS10A4L5Range202Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range202Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range202 {R J : Nat}
    (hR : 202 ≤ R ∧ R < 206) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range202Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range202Keys erdos1011PriceS10A4L5Range202Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range202
