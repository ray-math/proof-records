import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range73Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range73Table : List Erdos1011PriceWitness := [
  ⟨73, 1, 8, 8, 24⟩,
  ⟨73, 8, 8, 8, 24⟩,
  ⟨73, 9, 8, 8, 32⟩,
  ⟨73, 64, 8, 8, 24⟩,
  ⟨73, 65, 8, 8, 32⟩,
  ⟨73, 72, 8, 8, 32⟩,
  ⟨73, 73, 0, 8, 24⟩,
  ⟨74, 2, 8, 8, 24⟩,
  ⟨74, 8, 8, 8, 24⟩,
  ⟨74, 10, 8, 8, 32⟩,
  ⟨74, 64, 8, 8, 24⟩,
  ⟨74, 66, 8, 8, 32⟩,
  ⟨74, 72, 8, 8, 32⟩,
  ⟨74, 74, 0, 8, 24⟩,
  ⟨75, 1, 8, 8, 32⟩,
  ⟨75, 2, 8, 8, 32⟩,
  ⟨75, 8, 8, 8, 32⟩,
  ⟨75, 9, 8, 8, 48⟩,
  ⟨75, 10, 8, 8, 48⟩,
  ⟨75, 64, 8, 8, 32⟩,
  ⟨75, 65, 8, 8, 48⟩,
  ⟨75, 66, 8, 8, 48⟩,
  ⟨75, 72, 8, 8, 48⟩,
  ⟨75, 73, 8, 8, 48⟩,
  ⟨75, 74, 8, 8, 48⟩,
  ⟨76, 4, 8, 8, 24⟩,
  ⟨76, 8, 8, 8, 24⟩,
  ⟨76, 64, 8, 8, 24⟩,
  ⟨76, 68, 8, 8, 32⟩,
  ⟨76, 72, 8, 8, 32⟩,
  ⟨77, 1, 8, 8, 32⟩,
  ⟨77, 4, 8, 8, 32⟩,
  ⟨77, 5, 8, 8, 48⟩,
  ⟨77, 8, 8, 8, 32⟩,
  ⟨77, 9, 8, 8, 48⟩,
  ⟨77, 64, 8, 8, 32⟩,
  ⟨77, 65, 8, 8, 48⟩,
  ⟨77, 68, 8, 8, 48⟩,
  ⟨77, 69, 8, 8, 48⟩,
  ⟨77, 72, 8, 8, 48⟩,
  ⟨77, 73, 8, 8, 48⟩,
  ⟨78, 2, 8, 8, 32⟩,
  ⟨78, 4, 8, 8, 32⟩,
  ⟨78, 8, 8, 8, 32⟩,
  ⟨78, 10, 8, 8, 48⟩,
  ⟨78, 64, 8, 8, 32⟩,
  ⟨78, 66, 8, 8, 48⟩,
  ⟨78, 68, 8, 8, 48⟩,
  ⟨78, 72, 8, 8, 48⟩,
  ⟨78, 74, 8, 8, 48⟩,
  ⟨79, 1, 8, 8, 40⟩,
  ⟨79, 2, 8, 8, 40⟩,
  ⟨79, 4, 8, 8, 40⟩,
  ⟨79, 5, 8, 8, 64⟩,
  ⟨79, 8, 8, 8, 40⟩,
  ⟨79, 9, 8, 8, 64⟩,
  ⟨79, 10, 8, 8, 64⟩,
  ⟨79, 64, 8, 8, 40⟩,
  ⟨79, 65, 8, 8, 64⟩,
  ⟨79, 66, 8, 8, 64⟩,
  ⟨79, 68, 8, 8, 64⟩,
  ⟨79, 69, 8, 8, 72⟩,
  ⟨79, 72, 8, 8, 64⟩,
  ⟨79, 73, 8, 8, 72⟩,
  ⟨79, 74, 8, 8, 72⟩,
  ⟨80, 16, 8, 8, 16⟩,
  ⟨80, 64, 8, 8, 16⟩,
  ⟨80, 80, 0, 8, 16⟩,
  ⟨81, 1, 8, 8, 24⟩,
  ⟨81, 16, 8, 8, 24⟩,
  ⟨81, 64, 8, 8, 24⟩,
  ⟨81, 65, 8, 8, 32⟩,
  ⟨81, 80, 8, 8, 32⟩,
  ⟨82, 2, 8, 8, 24⟩,
  ⟨82, 16, 8, 8, 24⟩,
  ⟨82, 18, 8, 8, 32⟩,
  ⟨82, 64, 8, 8, 24⟩,
  ⟨82, 66, 8, 8, 32⟩,
  ⟨82, 80, 8, 8, 32⟩,
  ⟨82, 82, 0, 8, 24⟩]

theorem erdos1011PriceS10A4L5Range73Keys : erdos1011PriceS10A4L5Range73Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range73Domain 73 10 := by decide +kernel

theorem erdos1011PriceS10A4L5Range73Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range73Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range73 {R J : Nat}
    (hR : 73 ≤ R ∧ R < 83) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range73Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range73Keys erdos1011PriceS10A4L5Range73Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range73
