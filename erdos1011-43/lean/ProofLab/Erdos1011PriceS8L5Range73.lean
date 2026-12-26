import ProofLab.Erdos1011PriceS8L5Base

def erdos1011PriceS8L5Range73Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceS8L5Range73Table : List Erdos1011PriceWitness := [
  ⟨73, 1, 8, 6, 28⟩,
  ⟨73, 8, 8, 6, 28⟩,
  ⟨73, 9, 8, 8, 36⟩,
  ⟨73, 64, 6, 10, 26⟩,
  ⟨73, 65, 6, 10, 34⟩,
  ⟨73, 72, 6, 10, 34⟩,
  ⟨73, 73, 0, 10, 30⟩,
  ⟨74, 2, 8, 6, 28⟩,
  ⟨74, 8, 8, 6, 28⟩,
  ⟨74, 10, 8, 8, 36⟩,
  ⟨74, 64, 6, 10, 26⟩,
  ⟨74, 66, 6, 10, 34⟩,
  ⟨74, 72, 6, 10, 34⟩,
  ⟨74, 74, 0, 10, 30⟩,
  ⟨75, 1, 8, 6, 34⟩,
  ⟨75, 2, 8, 6, 34⟩,
  ⟨75, 8, 8, 4, 32⟩,
  ⟨75, 9, 8, 6, 50⟩,
  ⟨75, 10, 8, 6, 50⟩,
  ⟨75, 64, 6, 8, 32⟩,
  ⟨75, 65, 6, 8, 46⟩,
  ⟨75, 66, 6, 8, 46⟩,
  ⟨75, 72, 6, 8, 46⟩,
  ⟨75, 73, 6, 8, 50⟩,
  ⟨75, 74, 6, 8, 50⟩,
  ⟨76, 4, 8, 8, 26⟩,
  ⟨76, 8, 8, 8, 26⟩,
  ⟨76, 64, 8, 8, 26⟩,
  ⟨76, 68, 6, 10, 36⟩,
  ⟨76, 72, 6, 10, 36⟩,
  ⟨77, 1, 8, 4, 32⟩,
  ⟨77, 4, 8, 6, 34⟩,
  ⟨77, 5, 8, 6, 50⟩,
  ⟨77, 8, 8, 6, 34⟩,
  ⟨77, 9, 8, 6, 50⟩,
  ⟨77, 64, 6, 8, 32⟩,
  ⟨77, 65, 6, 8, 46⟩,
  ⟨77, 68, 6, 8, 46⟩,
  ⟨77, 69, 6, 8, 50⟩,
  ⟨77, 72, 6, 8, 46⟩,
  ⟨77, 73, 6, 8, 50⟩,
  ⟨78, 2, 8, 6, 32⟩,
  ⟨78, 4, 8, 8, 32⟩,
  ⟨78, 8, 8, 6, 32⟩,
  ⟨78, 10, 6, 8, 48⟩,
  ⟨78, 64, 8, 8, 32⟩,
  ⟨78, 66, 6, 8, 48⟩,
  ⟨78, 68, 6, 8, 48⟩,
  ⟨78, 72, 6, 8, 48⟩,
  ⟨78, 74, 6, 8, 52⟩,
  ⟨79, 1, 6, 4, 36⟩,
  ⟨79, 2, 6, 6, 36⟩,
  ⟨79, 4, 6, 6, 36⟩,
  ⟨79, 5, 6, 6, 56⟩,
  ⟨79, 8, 6, 4, 36⟩,
  ⟨79, 9, 6, 6, 56⟩,
  ⟨79, 10, 6, 6, 56⟩,
  ⟨79, 64, 6, 6, 36⟩,
  ⟨79, 65, 6, 6, 56⟩,
  ⟨79, 66, 4, 8, 56⟩,
  ⟨79, 68, 4, 8, 56⟩,
  ⟨79, 69, 4, 8, 64⟩,
  ⟨79, 72, 6, 6, 56⟩,
  ⟨79, 73, 6, 8, 66⟩,
  ⟨79, 74, 4, 8, 64⟩,
  ⟨80, 16, 10, 8, 18⟩,
  ⟨80, 64, 8, 10, 18⟩,
  ⟨80, 80, 0, 10, 20⟩,
  ⟨81, 1, 8, 8, 26⟩,
  ⟨81, 16, 8, 8, 26⟩,
  ⟨81, 64, 8, 8, 26⟩,
  ⟨81, 65, 6, 10, 36⟩,
  ⟨81, 80, 6, 10, 36⟩,
  ⟨82, 2, 8, 6, 28⟩,
  ⟨82, 16, 8, 6, 28⟩,
  ⟨82, 18, 8, 8, 36⟩,
  ⟨82, 64, 6, 10, 26⟩,
  ⟨82, 66, 6, 10, 34⟩,
  ⟨82, 80, 6, 10, 34⟩,
  ⟨82, 82, 0, 10, 30⟩]

theorem erdos1011PriceS8L5Range73Keys : erdos1011PriceS8L5Range73Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS8L5Range73Domain 73 10 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS8L5Range73Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceS8L5Limit erdos1011PriceS8L5Bad erdos1011PriceS8L5Range73Table = true := by
  decide +kernel

theorem erdos1011PriceS8L5Range73 {R J : Nat}
    (hR : 73 ≤ R ∧ R < 83) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L5Limit R ∨ (R,J) ∈ erdos1011PriceS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS8L5Range73Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS8L5Range73Keys erdos1011PriceS8L5Range73Check hR hJdom hsub

#print axioms erdos1011PriceS8L5Range73
