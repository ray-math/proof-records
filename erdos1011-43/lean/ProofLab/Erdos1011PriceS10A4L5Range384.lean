import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range384Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range384Table : List Erdos1011PriceWitness := [
  ⟨384, 128, 8, 8, 16⟩,
  ⟨384, 256, 8, 8, 16⟩,
  ⟨384, 384, 0, 8, 16⟩,
  ⟨385, 1, 8, 8, 24⟩,
  ⟨385, 128, 8, 8, 24⟩,
  ⟨385, 129, 8, 8, 32⟩,
  ⟨385, 256, 8, 8, 24⟩,
  ⟨385, 257, 8, 8, 32⟩,
  ⟨385, 384, 8, 8, 32⟩,
  ⟨385, 385, 0, 8, 24⟩,
  ⟨386, 2, 8, 8, 24⟩,
  ⟨386, 128, 8, 8, 24⟩,
  ⟨386, 130, 8, 8, 32⟩,
  ⟨386, 256, 8, 8, 24⟩,
  ⟨386, 258, 8, 8, 32⟩,
  ⟨386, 384, 8, 8, 32⟩,
  ⟨386, 386, 0, 8, 24⟩,
  ⟨387, 1, 8, 8, 32⟩,
  ⟨387, 2, 8, 8, 32⟩,
  ⟨387, 128, 8, 8, 32⟩,
  ⟨387, 129, 8, 8, 48⟩,
  ⟨387, 130, 8, 8, 48⟩,
  ⟨387, 256, 8, 8, 32⟩,
  ⟨387, 257, 8, 8, 48⟩,
  ⟨387, 258, 8, 8, 48⟩,
  ⟨387, 384, 8, 8, 48⟩,
  ⟨387, 385, 8, 8, 48⟩,
  ⟨387, 386, 8, 8, 48⟩,
  ⟨388, 4, 8, 8, 24⟩,
  ⟨388, 128, 8, 8, 24⟩,
  ⟨388, 132, 8, 8, 32⟩,
  ⟨388, 256, 8, 8, 24⟩,
  ⟨388, 260, 8, 8, 32⟩,
  ⟨388, 384, 8, 8, 32⟩,
  ⟨388, 388, 0, 8, 24⟩,
  ⟨389, 1, 8, 8, 32⟩,
  ⟨389, 4, 8, 8, 32⟩,
  ⟨389, 5, 8, 8, 48⟩,
  ⟨389, 128, 8, 8, 32⟩,
  ⟨389, 129, 8, 8, 48⟩,
  ⟨389, 132, 8, 8, 48⟩,
  ⟨389, 133, 8, 8, 48⟩,
  ⟨389, 256, 8, 8, 32⟩,
  ⟨389, 257, 8, 8, 48⟩,
  ⟨389, 260, 8, 8, 48⟩,
  ⟨389, 261, 8, 8, 48⟩,
  ⟨389, 384, 8, 8, 48⟩,
  ⟨389, 385, 8, 8, 48⟩,
  ⟨389, 388, 8, 8, 48⟩,
  ⟨389, 389, 0, 8, 32⟩,
  ⟨390, 2, 8, 8, 32⟩,
  ⟨390, 4, 8, 8, 32⟩,
  ⟨390, 128, 8, 8, 32⟩,
  ⟨390, 130, 8, 8, 48⟩,
  ⟨390, 132, 8, 8, 48⟩,
  ⟨390, 256, 8, 8, 32⟩,
  ⟨390, 258, 8, 8, 48⟩,
  ⟨390, 260, 8, 8, 48⟩,
  ⟨390, 384, 8, 8, 48⟩,
  ⟨390, 386, 8, 8, 48⟩,
  ⟨390, 388, 8, 8, 48⟩,
  ⟨391, 1, 8, 8, 40⟩,
  ⟨391, 2, 8, 8, 40⟩,
  ⟨391, 4, 8, 8, 40⟩,
  ⟨391, 5, 8, 8, 64⟩,
  ⟨391, 128, 8, 8, 40⟩,
  ⟨391, 129, 8, 8, 64⟩,
  ⟨391, 130, 8, 8, 64⟩,
  ⟨391, 132, 8, 8, 64⟩,
  ⟨391, 133, 8, 8, 72⟩,
  ⟨391, 256, 8, 8, 40⟩,
  ⟨391, 257, 8, 8, 64⟩,
  ⟨391, 258, 8, 8, 64⟩,
  ⟨391, 260, 8, 8, 64⟩,
  ⟨391, 261, 8, 8, 72⟩,
  ⟨391, 384, 8, 8, 64⟩,
  ⟨391, 385, 8, 8, 72⟩,
  ⟨391, 386, 8, 8, 72⟩,
  ⟨391, 388, 8, 8, 72⟩,
  ⟨391, 389, 8, 8, 64⟩]

theorem erdos1011PriceS10A4L5Range384Keys : erdos1011PriceS10A4L5Range384Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range384Domain 384 8 := by decide +kernel

theorem erdos1011PriceS10A4L5Range384Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range384Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range384 {R J : Nat}
    (hR : 384 ≤ R ∧ R < 392) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range384Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range384Keys erdos1011PriceS10A4L5Range384Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range384
