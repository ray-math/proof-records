import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range44Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range44Table : List Erdos1011PriceWitness := [
  ⟨44, 4, 8, 8, 24⟩,
  ⟨44, 8, 8, 8, 24⟩,
  ⟨44, 32, 8, 8, 24⟩,
  ⟨44, 36, 8, 8, 32⟩,
  ⟨44, 40, 8, 8, 32⟩,
  ⟨45, 1, 8, 8, 32⟩,
  ⟨45, 4, 8, 8, 32⟩,
  ⟨45, 5, 8, 8, 48⟩,
  ⟨45, 8, 8, 8, 32⟩,
  ⟨45, 9, 8, 8, 48⟩,
  ⟨45, 32, 8, 8, 32⟩,
  ⟨45, 33, 8, 8, 48⟩,
  ⟨45, 36, 8, 8, 48⟩,
  ⟨45, 37, 8, 8, 48⟩,
  ⟨45, 40, 8, 8, 48⟩,
  ⟨45, 41, 8, 8, 48⟩,
  ⟨46, 2, 8, 8, 32⟩,
  ⟨46, 4, 8, 8, 32⟩,
  ⟨46, 8, 8, 8, 32⟩,
  ⟨46, 10, 8, 8, 48⟩,
  ⟨46, 32, 8, 6, 32⟩,
  ⟨46, 34, 8, 8, 48⟩,
  ⟨46, 36, 8, 8, 48⟩,
  ⟨46, 40, 8, 8, 48⟩,
  ⟨46, 42, 8, 8, 48⟩,
  ⟨47, 1, 8, 8, 40⟩,
  ⟨47, 2, 8, 8, 40⟩,
  ⟨47, 4, 8, 8, 40⟩,
  ⟨47, 5, 6, 8, 64⟩,
  ⟨47, 8, 8, 6, 40⟩,
  ⟨47, 9, 8, 8, 64⟩,
  ⟨47, 10, 8, 8, 64⟩,
  ⟨47, 32, 8, 6, 38⟩,
  ⟨47, 33, 8, 8, 64⟩,
  ⟨47, 34, 8, 8, 64⟩,
  ⟨47, 36, 8, 8, 64⟩,
  ⟨47, 37, 6, 8, 72⟩,
  ⟨47, 40, 8, 8, 64⟩,
  ⟨47, 41, 8, 8, 72⟩,
  ⟨47, 42, 8, 8, 72⟩,
  ⟨48, 16, 8, 8, 16⟩,
  ⟨48, 32, 8, 8, 16⟩,
  ⟨49, 1, 8, 8, 24⟩,
  ⟨49, 16, 8, 8, 24⟩,
  ⟨49, 17, 8, 8, 32⟩,
  ⟨49, 32, 8, 8, 24⟩,
  ⟨49, 33, 8, 8, 32⟩,
  ⟨50, 2, 8, 8, 24⟩,
  ⟨50, 16, 8, 8, 24⟩,
  ⟨50, 18, 8, 8, 32⟩,
  ⟨50, 32, 8, 8, 24⟩,
  ⟨50, 34, 8, 8, 32⟩,
  ⟨51, 1, 8, 8, 32⟩,
  ⟨51, 2, 8, 8, 32⟩,
  ⟨51, 16, 8, 8, 32⟩,
  ⟨51, 17, 8, 8, 48⟩,
  ⟨51, 18, 8, 8, 48⟩,
  ⟨51, 32, 8, 8, 32⟩,
  ⟨51, 33, 8, 8, 48⟩,
  ⟨51, 34, 8, 8, 48⟩,
  ⟨52, 4, 8, 8, 24⟩,
  ⟨52, 16, 8, 8, 24⟩,
  ⟨52, 20, 8, 8, 32⟩,
  ⟨52, 32, 8, 8, 24⟩,
  ⟨52, 36, 8, 8, 32⟩,
  ⟨53, 1, 8, 8, 32⟩,
  ⟨53, 4, 8, 6, 32⟩,
  ⟨53, 5, 8, 8, 48⟩,
  ⟨53, 16, 8, 8, 32⟩,
  ⟨53, 17, 8, 8, 48⟩,
  ⟨53, 20, 8, 8, 48⟩,
  ⟨53, 21, 8, 8, 48⟩,
  ⟨53, 32, 8, 8, 32⟩,
  ⟨53, 33, 8, 8, 48⟩,
  ⟨53, 36, 8, 8, 48⟩,
  ⟨53, 37, 8, 8, 48⟩]

theorem erdos1011PriceS10A4L9Range44Keys : erdos1011PriceS10A4L9Range44Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range44Domain 44 10 := by decide +kernel

theorem erdos1011PriceS10A4L9Range44Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range44Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range44 {R J : Nat}
    (hR : 44 ≤ R ∧ R < 54) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range44Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range44Keys erdos1011PriceS10A4L9Range44Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range44
