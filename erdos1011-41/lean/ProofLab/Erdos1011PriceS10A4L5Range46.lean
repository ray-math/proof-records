import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range46Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range46Table : List Erdos1011PriceWitness := [
  ⟨46, 2, 8, 8, 32⟩,
  ⟨46, 4, 8, 8, 32⟩,
  ⟨46, 8, 8, 8, 32⟩,
  ⟨46, 10, 8, 8, 48⟩,
  ⟨46, 32, 8, 8, 32⟩,
  ⟨46, 34, 8, 8, 48⟩,
  ⟨46, 36, 8, 8, 48⟩,
  ⟨46, 40, 8, 8, 48⟩,
  ⟨46, 42, 8, 8, 48⟩,
  ⟨47, 1, 8, 8, 40⟩,
  ⟨47, 2, 8, 8, 40⟩,
  ⟨47, 4, 8, 8, 40⟩,
  ⟨47, 5, 8, 8, 64⟩,
  ⟨47, 8, 8, 8, 40⟩,
  ⟨47, 9, 8, 8, 64⟩,
  ⟨47, 10, 8, 8, 64⟩,
  ⟨47, 32, 8, 8, 40⟩,
  ⟨47, 33, 8, 8, 64⟩,
  ⟨47, 34, 8, 8, 64⟩,
  ⟨47, 36, 8, 8, 64⟩,
  ⟨47, 37, 8, 8, 72⟩,
  ⟨47, 40, 8, 8, 64⟩,
  ⟨47, 41, 8, 8, 72⟩,
  ⟨47, 42, 8, 8, 72⟩,
  ⟨48, 16, 8, 8, 16⟩,
  ⟨48, 32, 8, 8, 16⟩,
  ⟨48, 48, 0, 8, 16⟩,
  ⟨49, 1, 8, 8, 24⟩,
  ⟨49, 16, 8, 8, 24⟩,
  ⟨49, 32, 8, 8, 24⟩,
  ⟨49, 33, 8, 8, 32⟩,
  ⟨49, 48, 8, 8, 32⟩,
  ⟨50, 2, 8, 8, 24⟩,
  ⟨50, 16, 8, 8, 24⟩,
  ⟨50, 18, 8, 8, 32⟩,
  ⟨50, 32, 8, 8, 24⟩,
  ⟨50, 34, 8, 8, 32⟩,
  ⟨50, 48, 8, 8, 32⟩,
  ⟨50, 50, 0, 8, 24⟩,
  ⟨51, 1, 8, 8, 32⟩,
  ⟨51, 2, 8, 8, 32⟩,
  ⟨51, 16, 8, 8, 32⟩,
  ⟨51, 18, 8, 8, 48⟩,
  ⟨51, 32, 8, 8, 32⟩,
  ⟨51, 33, 8, 8, 48⟩,
  ⟨51, 34, 8, 8, 48⟩,
  ⟨51, 48, 8, 8, 48⟩,
  ⟨51, 50, 8, 8, 48⟩,
  ⟨52, 4, 8, 8, 24⟩,
  ⟨52, 16, 8, 8, 24⟩,
  ⟨52, 20, 8, 8, 32⟩,
  ⟨52, 32, 8, 8, 24⟩,
  ⟨52, 36, 8, 8, 32⟩,
  ⟨52, 48, 8, 8, 32⟩,
  ⟨52, 52, 0, 8, 24⟩,
  ⟨53, 1, 8, 8, 32⟩,
  ⟨53, 4, 8, 8, 32⟩,
  ⟨53, 5, 8, 8, 48⟩,
  ⟨53, 16, 8, 8, 32⟩,
  ⟨53, 20, 8, 8, 48⟩,
  ⟨53, 32, 8, 8, 32⟩,
  ⟨53, 33, 8, 8, 48⟩,
  ⟨53, 36, 8, 8, 48⟩,
  ⟨53, 37, 8, 8, 48⟩,
  ⟨53, 48, 8, 8, 48⟩,
  ⟨53, 52, 8, 8, 48⟩,
  ⟨54, 2, 8, 8, 32⟩,
  ⟨54, 4, 8, 8, 32⟩,
  ⟨54, 16, 8, 8, 32⟩,
  ⟨54, 18, 8, 8, 48⟩,
  ⟨54, 20, 8, 8, 48⟩,
  ⟨54, 32, 8, 8, 32⟩,
  ⟨54, 34, 8, 8, 48⟩,
  ⟨54, 36, 8, 8, 48⟩,
  ⟨54, 48, 8, 8, 48⟩,
  ⟨54, 50, 8, 8, 48⟩,
  ⟨54, 52, 8, 8, 48⟩]

theorem erdos1011PriceS10A4L5Range46Keys : erdos1011PriceS10A4L5Range46Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range46Domain 46 9 := by decide +kernel

theorem erdos1011PriceS10A4L5Range46Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range46Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range46 {R J : Nat}
    (hR : 46 ≤ R ∧ R < 55) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range46Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range46Keys erdos1011PriceS10A4L5Range46Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range46
