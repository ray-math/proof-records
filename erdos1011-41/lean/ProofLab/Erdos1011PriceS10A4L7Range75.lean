import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range75Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range75Table : List Erdos1011PriceWitness := [
  ⟨75, 1, 8, 8, 32⟩,
  ⟨75, 2, 8, 8, 32⟩,
  ⟨75, 8, 8, 8, 32⟩,
  ⟨75, 9, 8, 8, 48⟩,
  ⟨75, 10, 8, 8, 48⟩,
  ⟨75, 64, 8, 8, 32⟩,
  ⟨75, 66, 8, 8, 48⟩,
  ⟨75, 72, 8, 8, 48⟩,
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
  ⟨77, 68, 8, 8, 48⟩,
  ⟨77, 72, 8, 8, 48⟩,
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
  ⟨79, 66, 8, 8, 64⟩,
  ⟨79, 68, 8, 8, 64⟩,
  ⟨79, 72, 8, 8, 64⟩,
  ⟨79, 74, 8, 8, 72⟩,
  ⟨80, 16, 8, 8, 16⟩,
  ⟨80, 64, 8, 8, 16⟩,
  ⟨80, 80, 0, 8, 16⟩,
  ⟨81, 1, 8, 8, 24⟩,
  ⟨81, 16, 8, 8, 24⟩,
  ⟨81, 17, 8, 8, 32⟩,
  ⟨81, 64, 8, 8, 24⟩,
  ⟨81, 80, 8, 8, 32⟩,
  ⟨82, 2, 8, 8, 24⟩,
  ⟨82, 16, 8, 8, 24⟩,
  ⟨82, 18, 8, 8, 32⟩,
  ⟨82, 64, 8, 8, 24⟩,
  ⟨82, 66, 8, 8, 32⟩,
  ⟨82, 80, 8, 8, 32⟩,
  ⟨82, 82, 0, 8, 24⟩,
  ⟨83, 1, 8, 8, 32⟩,
  ⟨83, 2, 8, 8, 32⟩,
  ⟨83, 16, 8, 8, 32⟩,
  ⟨83, 17, 8, 8, 48⟩,
  ⟨83, 18, 8, 8, 48⟩,
  ⟨83, 64, 8, 8, 32⟩,
  ⟨83, 66, 8, 8, 48⟩,
  ⟨83, 80, 8, 8, 48⟩,
  ⟨83, 82, 8, 8, 48⟩,
  ⟨84, 4, 8, 8, 24⟩,
  ⟨84, 16, 8, 8, 24⟩,
  ⟨84, 20, 8, 8, 32⟩,
  ⟨84, 64, 8, 8, 24⟩,
  ⟨84, 68, 8, 8, 32⟩,
  ⟨84, 80, 8, 8, 32⟩,
  ⟨84, 84, 0, 8, 24⟩]

theorem erdos1011PriceS10A4L7Range75Keys : erdos1011PriceS10A4L7Range75Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range75Domain 75 10 := by decide +kernel

theorem erdos1011PriceS10A4L7Range75Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range75Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range75 {R J : Nat}
    (hR : 75 ≤ R ∧ R < 85) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range75Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range75Keys erdos1011PriceS10A4L7Range75Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range75
