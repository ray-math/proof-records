import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range414Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range414Table : List Erdos1011PriceWitness := [
  ⟨414, 2, 8, 6, 46⟩,
  ⟨414, 4, 6, 8, 46⟩,
  ⟨414, 8, 6, 8, 46⟩,
  ⟨414, 10, 6, 8, 72⟩,
  ⟨414, 16, 6, 6, 48⟩,
  ⟨414, 18, 6, 6, 74⟩,
  ⟨414, 20, 6, 8, 70⟩,
  ⟨414, 128, 6, 6, 48⟩,
  ⟨414, 130, 6, 6, 74⟩,
  ⟨414, 132, 6, 8, 70⟩,
  ⟨414, 136, 6, 8, 70⟩,
  ⟨414, 138, 6, 8, 84⟩,
  ⟨414, 144, 6, 8, 72⟩,
  ⟨414, 146, 6, 8, 86⟩,
  ⟨414, 148, 6, 8, 82⟩,
  ⟨414, 256, 8, 6, 46⟩,
  ⟨414, 258, 6, 6, 76⟩,
  ⟨414, 260, 6, 8, 72⟩,
  ⟨414, 264, 6, 8, 72⟩,
  ⟨414, 266, 6, 8, 86⟩,
  ⟨414, 272, 6, 6, 74⟩,
  ⟨414, 274, 6, 8, 88⟩,
  ⟨414, 276, 6, 8, 84⟩,
  ⟨415, 1, 6, 6, 42⟩,
  ⟨415, 2, 6, 6, 42⟩,
  ⟨415, 4, 6, 6, 42⟩,
  ⟨415, 5, 4, 6, 72⟩,
  ⟨415, 8, 6, 6, 42⟩,
  ⟨415, 9, 4, 6, 72⟩,
  ⟨415, 10, 4, 6, 72⟩,
  ⟨415, 16, 6, 4, 42⟩,
  ⟨415, 17, 4, 6, 72⟩,
  ⟨415, 18, 4, 6, 72⟩,
  ⟨415, 20, 4, 6, 72⟩,
  ⟨415, 21, 4, 8, 86⟩,
  ⟨415, 128, 6, 4, 42⟩,
  ⟨415, 129, 4, 6, 72⟩,
  ⟨415, 130, 4, 6, 72⟩,
  ⟨415, 132, 4, 6, 72⟩,
  ⟨415, 133, 4, 8, 86⟩,
  ⟨415, 136, 4, 6, 72⟩,
  ⟨415, 137, 4, 8, 86⟩,
  ⟨415, 138, 4, 8, 86⟩,
  ⟨415, 144, 4, 6, 72⟩,
  ⟨415, 145, 4, 6, 88⟩,
  ⟨415, 146, 4, 6, 88⟩,
  ⟨415, 148, 4, 6, 88⟩,
  ⟨415, 149, 4, 8, 92⟩,
  ⟨415, 256, 6, 6, 42⟩,
  ⟨415, 258, 4, 6, 72⟩,
  ⟨415, 260, 4, 6, 72⟩,
  ⟨415, 264, 4, 6, 72⟩,
  ⟨415, 266, 4, 8, 84⟩,
  ⟨415, 272, 4, 6, 72⟩,
  ⟨415, 274, 4, 8, 86⟩,
  ⟨415, 276, 4, 8, 86⟩,
  ⟨416, 32, 8, 8, 24⟩,
  ⟨416, 128, 8, 8, 24⟩,
  ⟨416, 160, 8, 8, 32⟩,
  ⟨416, 256, 8, 8, 24⟩,
  ⟨416, 288, 8, 8, 32⟩,
  ⟨417, 1, 8, 8, 32⟩,
  ⟨417, 32, 8, 6, 32⟩,
  ⟨417, 33, 8, 8, 48⟩,
  ⟨417, 128, 8, 8, 32⟩,
  ⟨417, 129, 8, 8, 48⟩,
  ⟨417, 160, 8, 8, 48⟩,
  ⟨417, 161, 8, 8, 48⟩,
  ⟨417, 256, 8, 8, 32⟩,
  ⟨417, 288, 8, 8, 48⟩]

theorem erdos1011PriceS10A4L9Range414Keys : erdos1011PriceS10A4L9Range414Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range414Domain 414 4 := by decide +kernel

theorem erdos1011PriceS10A4L9Range414Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range414Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range414 {R J : Nat}
    (hR : 414 ≤ R ∧ R < 418) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range414Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range414Keys erdos1011PriceS10A4L9Range414Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range414
