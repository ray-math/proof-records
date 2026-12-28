import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range74Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range74Table : List Erdos1011PriceWitness := [
  ⟨74, 2, 8, 6, 22⟩,
  ⟨74, 8, 6, 6, 24⟩,
  ⟨74, 10, 6, 8, 32⟩,
  ⟨74, 64, 6, 8, 22⟩,
  ⟨74, 66, 6, 8, 30⟩,
  ⟨74, 72, 6, 8, 28⟩,
  ⟨74, 74, 0, 8, 24⟩,
  ⟨75, 1, 6, 8, 28⟩,
  ⟨75, 2, 6, 6, 30⟩,
  ⟨75, 8, 6, 6, 30⟩,
  ⟨75, 9, 6, 8, 42⟩,
  ⟨75, 10, 6, 6, 46⟩,
  ⟨75, 64, 6, 6, 30⟩,
  ⟨75, 65, 6, 8, 40⟩,
  ⟨75, 66, 6, 6, 44⟩,
  ⟨75, 72, 6, 6, 42⟩,
  ⟨75, 73, 6, 8, 42⟩,
  ⟨75, 74, 6, 8, 46⟩,
  ⟨76, 4, 8, 8, 24⟩,
  ⟨76, 8, 8, 8, 24⟩,
  ⟨76, 64, 8, 6, 24⟩,
  ⟨76, 68, 8, 8, 32⟩,
  ⟨76, 72, 6, 8, 32⟩,
  ⟨77, 1, 6, 6, 30⟩,
  ⟨77, 4, 6, 6, 30⟩,
  ⟨77, 5, 6, 6, 46⟩,
  ⟨77, 8, 6, 8, 28⟩,
  ⟨77, 9, 6, 8, 42⟩,
  ⟨77, 64, 6, 6, 30⟩,
  ⟨77, 65, 6, 6, 42⟩,
  ⟨77, 68, 6, 6, 44⟩,
  ⟨77, 69, 6, 8, 46⟩,
  ⟨77, 72, 6, 8, 40⟩,
  ⟨77, 73, 6, 8, 42⟩,
  ⟨78, 2, 6, 6, 30⟩,
  ⟨78, 4, 6, 8, 28⟩,
  ⟨78, 8, 6, 6, 30⟩,
  ⟨78, 10, 6, 8, 44⟩,
  ⟨78, 64, 6, 6, 30⟩,
  ⟨78, 66, 6, 6, 44⟩,
  ⟨78, 68, 6, 8, 42⟩,
  ⟨78, 72, 6, 6, 42⟩,
  ⟨78, 74, 6, 8, 46⟩,
  ⟨79, 1, 6, 6, 30⟩,
  ⟨79, 2, 6, 6, 30⟩,
  ⟨79, 4, 6, 6, 30⟩,
  ⟨79, 5, 6, 6, 52⟩,
  ⟨79, 8, 6, 6, 30⟩,
  ⟨79, 9, 6, 6, 50⟩,
  ⟨79, 10, 6, 6, 52⟩,
  ⟨79, 64, 6, 4, 30⟩,
  ⟨79, 65, 6, 6, 48⟩,
  ⟨79, 66, 6, 6, 50⟩,
  ⟨79, 68, 6, 6, 50⟩,
  ⟨79, 69, 4, 8, 60⟩,
  ⟨79, 72, 6, 6, 48⟩,
  ⟨79, 73, 6, 6, 56⟩,
  ⟨79, 74, 4, 8, 60⟩,
  ⟨80, 16, 6, 6, 16⟩,
  ⟨80, 64, 6, 6, 16⟩,
  ⟨80, 80, 0, 8, 16⟩,
  ⟨81, 1, 6, 8, 22⟩,
  ⟨81, 16, 8, 6, 22⟩,
  ⟨81, 17, 6, 8, 30⟩,
  ⟨81, 64, 6, 6, 24⟩,
  ⟨81, 65, 6, 8, 28⟩,
  ⟨81, 80, 6, 8, 32⟩,
  ⟨81, 81, 0, 8, 24⟩,
  ⟨82, 2, 6, 8, 22⟩,
  ⟨82, 16, 6, 6, 24⟩,
  ⟨82, 18, 6, 8, 28⟩,
  ⟨82, 64, 8, 6, 22⟩,
  ⟨82, 66, 6, 8, 30⟩,
  ⟨82, 80, 6, 8, 32⟩,
  ⟨82, 82, 0, 8, 24⟩]

theorem erdos1011PriceS9A4L9Range74Keys : erdos1011PriceS9A4L9Range74Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range74Domain 74 9 := by decide +kernel

theorem erdos1011PriceS9A4L9Range74Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range74Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range74 {R J : Nat}
    (hR : 74 ≤ R ∧ R < 83) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range74Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range74Keys erdos1011PriceS9A4L9Range74Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range74
