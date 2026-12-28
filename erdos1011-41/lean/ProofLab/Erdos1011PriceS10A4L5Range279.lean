import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range279Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range279Table : List Erdos1011PriceWitness := [
  ⟨279, 1, 8, 8, 40⟩,
  ⟨279, 2, 8, 8, 40⟩,
  ⟨279, 4, 8, 8, 40⟩,
  ⟨279, 5, 8, 8, 64⟩,
  ⟨279, 16, 8, 8, 40⟩,
  ⟨279, 18, 8, 8, 64⟩,
  ⟨279, 20, 8, 8, 64⟩,
  ⟨279, 256, 8, 8, 40⟩,
  ⟨279, 257, 8, 8, 64⟩,
  ⟨279, 258, 8, 8, 64⟩,
  ⟨279, 260, 8, 8, 64⟩,
  ⟨279, 261, 8, 8, 72⟩,
  ⟨279, 272, 8, 8, 64⟩,
  ⟨279, 274, 8, 8, 72⟩,
  ⟨279, 276, 8, 8, 72⟩,
  ⟨280, 8, 8, 8, 24⟩,
  ⟨280, 16, 8, 8, 24⟩,
  ⟨280, 256, 8, 8, 24⟩,
  ⟨280, 264, 8, 8, 32⟩,
  ⟨280, 272, 8, 8, 32⟩,
  ⟨281, 1, 8, 8, 32⟩,
  ⟨281, 8, 8, 8, 32⟩,
  ⟨281, 9, 8, 8, 48⟩,
  ⟨281, 16, 8, 8, 32⟩,
  ⟨281, 256, 8, 8, 32⟩,
  ⟨281, 257, 8, 8, 48⟩,
  ⟨281, 264, 8, 8, 48⟩,
  ⟨281, 265, 8, 8, 48⟩,
  ⟨281, 272, 8, 8, 48⟩,
  ⟨282, 2, 8, 8, 32⟩,
  ⟨282, 8, 8, 8, 32⟩,
  ⟨282, 10, 8, 8, 48⟩,
  ⟨282, 16, 8, 8, 32⟩,
  ⟨282, 18, 8, 8, 48⟩,
  ⟨282, 256, 8, 8, 32⟩,
  ⟨282, 258, 8, 8, 48⟩,
  ⟨282, 264, 8, 8, 48⟩,
  ⟨282, 266, 8, 8, 48⟩,
  ⟨282, 272, 8, 8, 48⟩,
  ⟨282, 274, 8, 8, 48⟩,
  ⟨283, 1, 8, 8, 40⟩,
  ⟨283, 2, 8, 8, 40⟩,
  ⟨283, 8, 8, 8, 40⟩,
  ⟨283, 9, 8, 8, 64⟩,
  ⟨283, 10, 8, 8, 64⟩,
  ⟨283, 16, 8, 8, 40⟩,
  ⟨283, 18, 8, 8, 64⟩,
  ⟨283, 256, 8, 8, 40⟩,
  ⟨283, 257, 8, 8, 64⟩,
  ⟨283, 258, 8, 8, 64⟩,
  ⟨283, 264, 8, 8, 64⟩,
  ⟨283, 265, 8, 8, 72⟩,
  ⟨283, 266, 8, 8, 72⟩,
  ⟨283, 272, 8, 8, 64⟩,
  ⟨283, 274, 8, 8, 72⟩,
  ⟨284, 4, 8, 8, 32⟩,
  ⟨284, 8, 8, 8, 32⟩,
  ⟨284, 16, 8, 8, 32⟩,
  ⟨284, 20, 8, 8, 48⟩,
  ⟨284, 256, 8, 8, 32⟩,
  ⟨284, 260, 8, 8, 48⟩,
  ⟨284, 264, 8, 8, 48⟩,
  ⟨284, 272, 8, 8, 48⟩,
  ⟨284, 276, 8, 8, 48⟩,
  ⟨285, 1, 8, 8, 40⟩,
  ⟨285, 4, 8, 8, 40⟩,
  ⟨285, 5, 8, 8, 64⟩,
  ⟨285, 8, 8, 8, 40⟩,
  ⟨285, 9, 8, 8, 64⟩,
  ⟨285, 16, 8, 8, 40⟩,
  ⟨285, 20, 8, 8, 64⟩,
  ⟨285, 256, 8, 8, 40⟩,
  ⟨285, 257, 8, 8, 64⟩,
  ⟨285, 260, 8, 8, 64⟩,
  ⟨285, 261, 8, 8, 72⟩,
  ⟨285, 264, 8, 8, 64⟩,
  ⟨285, 265, 8, 8, 72⟩,
  ⟨285, 272, 8, 8, 64⟩,
  ⟨285, 276, 8, 8, 72⟩]

theorem erdos1011PriceS10A4L5Range279Keys : erdos1011PriceS10A4L5Range279Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range279Domain 279 7 := by decide +kernel

theorem erdos1011PriceS10A4L5Range279Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range279Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range279 {R J : Nat}
    (hR : 279 ≤ R ∧ R < 286) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range279Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range279Keys erdos1011PriceS10A4L5Range279Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range279
