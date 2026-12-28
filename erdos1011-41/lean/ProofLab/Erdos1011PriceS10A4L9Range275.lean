import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range275Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range275Table : List Erdos1011PriceWitness := [
  ⟨275, 1, 8, 8, 32⟩,
  ⟨275, 2, 8, 8, 32⟩,
  ⟨275, 16, 8, 8, 32⟩,
  ⟨275, 17, 8, 8, 48⟩,
  ⟨275, 18, 8, 8, 48⟩,
  ⟨275, 256, 8, 8, 32⟩,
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
  ⟨277, 4, 8, 6, 32⟩,
  ⟨277, 5, 8, 8, 48⟩,
  ⟨277, 16, 8, 8, 32⟩,
  ⟨277, 17, 8, 8, 48⟩,
  ⟨277, 20, 8, 8, 48⟩,
  ⟨277, 21, 8, 8, 48⟩,
  ⟨277, 256, 8, 8, 32⟩,
  ⟨277, 260, 8, 8, 48⟩,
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
  ⟨278, 276, 8, 8, 48⟩,
  ⟨279, 1, 8, 8, 40⟩,
  ⟨279, 2, 8, 8, 40⟩,
  ⟨279, 4, 8, 6, 40⟩,
  ⟨279, 5, 8, 8, 64⟩,
  ⟨279, 16, 8, 6, 38⟩,
  ⟨279, 17, 8, 8, 64⟩,
  ⟨279, 18, 8, 8, 64⟩,
  ⟨279, 20, 8, 8, 64⟩,
  ⟨279, 21, 8, 8, 72⟩,
  ⟨279, 256, 8, 8, 40⟩,
  ⟨279, 258, 6, 8, 64⟩,
  ⟨279, 260, 8, 8, 64⟩,
  ⟨279, 272, 8, 8, 64⟩,
  ⟨279, 274, 6, 8, 72⟩,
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
  ⟨281, 17, 8, 8, 48⟩,
  ⟨281, 256, 8, 8, 32⟩,
  ⟨281, 264, 8, 8, 48⟩,
  ⟨281, 272, 8, 8, 48⟩,
  ⟨282, 2, 8, 6, 32⟩,
  ⟨282, 8, 8, 8, 32⟩,
  ⟨282, 10, 8, 8, 48⟩,
  ⟨282, 16, 8, 8, 32⟩,
  ⟨282, 18, 8, 8, 48⟩,
  ⟨282, 256, 8, 8, 32⟩,
  ⟨282, 258, 8, 8, 48⟩,
  ⟨282, 264, 8, 8, 48⟩,
  ⟨282, 266, 8, 8, 48⟩,
  ⟨282, 272, 8, 8, 48⟩,
  ⟨282, 274, 8, 8, 48⟩]

theorem erdos1011PriceS10A4L9Range275Keys : erdos1011PriceS10A4L9Range275Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range275Domain 275 8 := by decide +kernel

theorem erdos1011PriceS10A4L9Range275Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range275Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range275 {R J : Nat}
    (hR : 275 ≤ R ∧ R < 283) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range275Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range275Keys erdos1011PriceS10A4L9Range275Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range275
