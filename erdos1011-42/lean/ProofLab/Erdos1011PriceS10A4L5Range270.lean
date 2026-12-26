import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range270Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range270Table : List Erdos1011PriceWitness := [
  ⟨270, 2, 8, 8, 32⟩,
  ⟨270, 4, 8, 8, 32⟩,
  ⟨270, 8, 8, 8, 32⟩,
  ⟨270, 10, 8, 8, 48⟩,
  ⟨270, 256, 8, 8, 32⟩,
  ⟨270, 258, 8, 8, 48⟩,
  ⟨270, 260, 8, 8, 48⟩,
  ⟨270, 264, 8, 8, 48⟩,
  ⟨270, 266, 8, 8, 48⟩,
  ⟨271, 1, 8, 8, 40⟩,
  ⟨271, 2, 8, 8, 40⟩,
  ⟨271, 4, 8, 8, 40⟩,
  ⟨271, 5, 8, 8, 64⟩,
  ⟨271, 8, 8, 8, 40⟩,
  ⟨271, 9, 8, 8, 64⟩,
  ⟨271, 10, 8, 8, 64⟩,
  ⟨271, 256, 8, 8, 40⟩,
  ⟨271, 257, 8, 8, 64⟩,
  ⟨271, 258, 8, 8, 64⟩,
  ⟨271, 260, 8, 8, 64⟩,
  ⟨271, 261, 8, 8, 72⟩,
  ⟨271, 264, 8, 8, 64⟩,
  ⟨271, 265, 8, 8, 72⟩,
  ⟨271, 266, 8, 8, 72⟩,
  ⟨272, 16, 8, 8, 16⟩,
  ⟨272, 256, 8, 8, 16⟩,
  ⟨272, 272, 0, 8, 16⟩,
  ⟨273, 1, 8, 8, 24⟩,
  ⟨273, 16, 8, 8, 24⟩,
  ⟨273, 256, 8, 8, 24⟩,
  ⟨273, 257, 8, 8, 32⟩,
  ⟨273, 272, 8, 8, 32⟩,
  ⟨274, 2, 8, 8, 24⟩,
  ⟨274, 16, 8, 8, 24⟩,
  ⟨274, 18, 8, 8, 32⟩,
  ⟨274, 256, 8, 8, 24⟩,
  ⟨274, 258, 8, 8, 32⟩,
  ⟨274, 272, 8, 8, 32⟩,
  ⟨274, 274, 0, 8, 24⟩,
  ⟨275, 1, 8, 8, 32⟩,
  ⟨275, 2, 8, 8, 32⟩,
  ⟨275, 16, 8, 8, 32⟩,
  ⟨275, 18, 8, 8, 48⟩,
  ⟨275, 256, 8, 8, 32⟩,
  ⟨275, 257, 8, 8, 48⟩,
  ⟨275, 258, 8, 8, 48⟩,
  ⟨275, 272, 8, 8, 48⟩,
  ⟨275, 274, 8, 8, 48⟩,
  ⟨276, 4, 8, 8, 24⟩,
  ⟨276, 16, 8, 8, 24⟩,
  ⟨276, 20, 8, 8, 32⟩,
  ⟨276, 256, 8, 8, 24⟩,
  ⟨276, 260, 8, 8, 32⟩,
  ⟨276, 272, 8, 8, 32⟩,
  ⟨276, 276, 0, 8, 24⟩,
  ⟨277, 1, 8, 8, 32⟩,
  ⟨277, 4, 8, 8, 32⟩,
  ⟨277, 5, 8, 8, 48⟩,
  ⟨277, 16, 8, 8, 32⟩,
  ⟨277, 20, 8, 8, 48⟩,
  ⟨277, 256, 8, 8, 32⟩,
  ⟨277, 257, 8, 8, 48⟩,
  ⟨277, 260, 8, 8, 48⟩,
  ⟨277, 261, 8, 8, 48⟩,
  ⟨277, 272, 8, 8, 48⟩,
  ⟨277, 276, 8, 8, 48⟩,
  ⟨278, 2, 8, 8, 32⟩,
  ⟨278, 4, 8, 8, 32⟩,
  ⟨278, 16, 8, 8, 32⟩,
  ⟨278, 18, 8, 8, 48⟩,
  ⟨278, 20, 8, 8, 48⟩,
  ⟨278, 256, 8, 8, 32⟩,
  ⟨278, 258, 8, 8, 48⟩,
  ⟨278, 260, 8, 8, 48⟩,
  ⟨278, 272, 8, 8, 48⟩,
  ⟨278, 274, 8, 8, 48⟩,
  ⟨278, 276, 8, 8, 48⟩]

theorem erdos1011PriceS10A4L5Range270Keys : erdos1011PriceS10A4L5Range270Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range270Domain 270 9 := by decide +kernel

theorem erdos1011PriceS10A4L5Range270Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range270Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range270 {R J : Nat}
    (hR : 270 ≤ R ∧ R < 279) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range270Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range270Keys erdos1011PriceS10A4L5Range270Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range270
