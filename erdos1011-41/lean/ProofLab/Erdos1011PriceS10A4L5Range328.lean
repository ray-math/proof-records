import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range328Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range328Table : List Erdos1011PriceWitness := [
  ⟨328, 8, 8, 8, 24⟩,
  ⟨328, 64, 8, 8, 24⟩,
  ⟨328, 72, 8, 8, 32⟩,
  ⟨328, 256, 8, 8, 24⟩,
  ⟨328, 264, 8, 8, 32⟩,
  ⟨328, 320, 8, 8, 32⟩,
  ⟨328, 328, 0, 8, 24⟩,
  ⟨329, 1, 8, 8, 32⟩,
  ⟨329, 8, 8, 8, 32⟩,
  ⟨329, 9, 8, 8, 48⟩,
  ⟨329, 64, 8, 8, 32⟩,
  ⟨329, 65, 8, 8, 48⟩,
  ⟨329, 72, 8, 8, 48⟩,
  ⟨329, 73, 8, 8, 48⟩,
  ⟨329, 256, 8, 8, 32⟩,
  ⟨329, 257, 8, 8, 48⟩,
  ⟨329, 264, 8, 8, 48⟩,
  ⟨329, 265, 8, 8, 48⟩,
  ⟨329, 320, 8, 8, 48⟩,
  ⟨329, 321, 8, 8, 48⟩,
  ⟨329, 328, 8, 8, 48⟩,
  ⟨329, 329, 0, 8, 32⟩,
  ⟨330, 2, 8, 8, 32⟩,
  ⟨330, 8, 8, 8, 32⟩,
  ⟨330, 10, 8, 8, 48⟩,
  ⟨330, 64, 8, 8, 32⟩,
  ⟨330, 66, 8, 8, 48⟩,
  ⟨330, 72, 8, 8, 48⟩,
  ⟨330, 74, 8, 8, 48⟩,
  ⟨330, 256, 8, 8, 32⟩,
  ⟨330, 258, 8, 8, 48⟩,
  ⟨330, 264, 8, 8, 48⟩,
  ⟨330, 266, 8, 8, 48⟩,
  ⟨330, 320, 8, 8, 48⟩,
  ⟨330, 322, 8, 8, 48⟩,
  ⟨330, 328, 8, 8, 48⟩,
  ⟨330, 330, 0, 8, 32⟩,
  ⟨331, 1, 8, 8, 40⟩,
  ⟨331, 2, 8, 8, 40⟩,
  ⟨331, 8, 8, 6, 40⟩,
  ⟨331, 9, 8, 8, 64⟩,
  ⟨331, 10, 8, 8, 64⟩,
  ⟨331, 64, 8, 8, 40⟩,
  ⟨331, 65, 8, 8, 64⟩,
  ⟨331, 66, 8, 8, 64⟩,
  ⟨331, 72, 8, 8, 64⟩,
  ⟨331, 73, 8, 8, 72⟩,
  ⟨331, 74, 8, 8, 72⟩,
  ⟨331, 256, 8, 8, 40⟩,
  ⟨331, 257, 8, 8, 64⟩,
  ⟨331, 258, 8, 8, 64⟩,
  ⟨331, 264, 8, 8, 64⟩,
  ⟨331, 265, 8, 8, 72⟩,
  ⟨331, 266, 8, 8, 72⟩,
  ⟨331, 320, 8, 8, 64⟩,
  ⟨331, 321, 6, 8, 70⟩,
  ⟨331, 322, 6, 8, 70⟩,
  ⟨331, 328, 8, 8, 72⟩,
  ⟨331, 329, 6, 8, 64⟩,
  ⟨331, 330, 6, 8, 64⟩,
  ⟨332, 4, 8, 8, 32⟩,
  ⟨332, 8, 8, 8, 32⟩,
  ⟨332, 64, 8, 8, 32⟩,
  ⟨332, 68, 8, 8, 48⟩,
  ⟨332, 72, 8, 8, 48⟩,
  ⟨332, 256, 8, 8, 32⟩,
  ⟨332, 260, 8, 8, 48⟩,
  ⟨332, 264, 8, 8, 48⟩,
  ⟨332, 320, 8, 8, 48⟩,
  ⟨332, 324, 8, 8, 48⟩,
  ⟨332, 328, 8, 8, 48⟩]

theorem erdos1011PriceS10A4L5Range328Keys : erdos1011PriceS10A4L5Range328Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range328Domain 328 5 := by decide +kernel

theorem erdos1011PriceS10A4L5Range328Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range328Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range328 {R J : Nat}
    (hR : 328 ≤ R ∧ R < 333) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range328Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range328Keys erdos1011PriceS10A4L5Range328Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range328
