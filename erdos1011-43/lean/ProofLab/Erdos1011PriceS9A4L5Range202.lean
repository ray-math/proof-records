import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range202Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L5Range202Table : List Erdos1011PriceWitness := [
  ⟨202, 2, 8, 6, 32⟩,
  ⟨202, 8, 8, 6, 32⟩,
  ⟨202, 10, 8, 8, 48⟩,
  ⟨202, 64, 8, 8, 32⟩,
  ⟨202, 66, 8, 8, 48⟩,
  ⟨202, 72, 8, 8, 48⟩,
  ⟨202, 74, 8, 8, 48⟩,
  ⟨202, 128, 8, 8, 32⟩,
  ⟨202, 130, 8, 8, 48⟩,
  ⟨202, 136, 8, 8, 48⟩,
  ⟨202, 138, 8, 8, 48⟩,
  ⟨202, 192, 6, 8, 44⟩,
  ⟨202, 194, 6, 8, 44⟩,
  ⟨202, 200, 6, 8, 44⟩,
  ⟨202, 202, 0, 8, 32⟩,
  ⟨203, 1, 8, 6, 40⟩,
  ⟨203, 2, 8, 6, 40⟩,
  ⟨203, 8, 8, 4, 38⟩,
  ⟨203, 9, 8, 6, 64⟩,
  ⟨203, 10, 8, 6, 64⟩,
  ⟨203, 64, 8, 8, 40⟩,
  ⟨203, 65, 6, 8, 62⟩,
  ⟨203, 66, 6, 8, 62⟩,
  ⟨203, 72, 6, 8, 64⟩,
  ⟨203, 73, 6, 8, 70⟩,
  ⟨203, 74, 6, 8, 70⟩,
  ⟨203, 128, 8, 8, 40⟩,
  ⟨203, 129, 6, 8, 62⟩,
  ⟨203, 130, 6, 8, 62⟩,
  ⟨203, 136, 6, 8, 64⟩,
  ⟨203, 137, 6, 8, 70⟩,
  ⟨203, 138, 6, 8, 70⟩,
  ⟨203, 192, 6, 8, 56⟩,
  ⟨203, 193, 4, 8, 60⟩,
  ⟨203, 194, 4, 8, 60⟩,
  ⟨203, 200, 6, 8, 64⟩,
  ⟨203, 201, 4, 8, 58⟩,
  ⟨203, 202, 4, 8, 58⟩,
  ⟨204, 4, 8, 8, 32⟩,
  ⟨204, 8, 8, 8, 32⟩,
  ⟨204, 64, 8, 8, 32⟩,
  ⟨204, 68, 8, 8, 48⟩,
  ⟨204, 72, 8, 8, 48⟩,
  ⟨204, 128, 8, 8, 32⟩,
  ⟨204, 132, 8, 8, 48⟩,
  ⟨204, 136, 8, 8, 48⟩,
  ⟨204, 192, 6, 8, 48⟩,
  ⟨204, 196, 6, 8, 46⟩,
  ⟨204, 200, 6, 8, 46⟩,
  ⟨205, 1, 8, 4, 38⟩,
  ⟨205, 4, 8, 6, 40⟩,
  ⟨205, 5, 8, 6, 64⟩,
  ⟨205, 8, 8, 6, 40⟩,
  ⟨205, 9, 8, 6, 64⟩,
  ⟨205, 64, 8, 8, 40⟩,
  ⟨205, 65, 6, 8, 64⟩,
  ⟨205, 68, 6, 8, 62⟩,
  ⟨205, 69, 6, 8, 70⟩,
  ⟨205, 72, 6, 8, 62⟩,
  ⟨205, 73, 6, 8, 70⟩,
  ⟨205, 128, 8, 8, 40⟩,
  ⟨205, 129, 6, 8, 64⟩,
  ⟨205, 132, 6, 8, 62⟩,
  ⟨205, 133, 6, 8, 70⟩,
  ⟨205, 136, 6, 8, 62⟩,
  ⟨205, 137, 6, 8, 70⟩,
  ⟨205, 192, 6, 8, 56⟩,
  ⟨205, 193, 6, 8, 64⟩,
  ⟨205, 196, 4, 8, 60⟩,
  ⟨205, 197, 4, 8, 58⟩,
  ⟨205, 200, 4, 8, 60⟩,
  ⟨205, 201, 4, 8, 58⟩]

theorem erdos1011PriceS9A4L5Range202Keys : erdos1011PriceS9A4L5Range202Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range202Domain 202 4 := by decide +kernel

theorem erdos1011PriceS9A4L5Range202Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range202Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range202 {R J : Nat}
    (hR : 202 ≤ R ∧ R < 206) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L5Range202Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range202Keys erdos1011PriceS9A4L5Range202Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range202
