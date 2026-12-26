import ProofLab.Erdos1011PriceS8L5Base

def erdos1011PriceS8L5Range104Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceS8L5Range104Table : List Erdos1011PriceWitness := [
  ⟨104, 8, 8, 6, 22⟩,
  ⟨104, 32, 8, 8, 24⟩,
  ⟨104, 40, 8, 8, 32⟩,
  ⟨104, 64, 8, 8, 24⟩,
  ⟨104, 72, 8, 8, 32⟩,
  ⟨104, 96, 4, 10, 32⟩,
  ⟨104, 104, 0, 10, 30⟩,
  ⟨105, 1, 8, 4, 30⟩,
  ⟨105, 8, 8, 4, 30⟩,
  ⟨105, 9, 6, 6, 44⟩,
  ⟨105, 32, 6, 8, 30⟩,
  ⟨105, 33, 6, 8, 44⟩,
  ⟨105, 40, 6, 8, 44⟩,
  ⟨105, 41, 6, 8, 46⟩,
  ⟨105, 64, 6, 8, 30⟩,
  ⟨105, 65, 6, 8, 44⟩,
  ⟨105, 72, 6, 8, 44⟩,
  ⟨105, 73, 6, 8, 46⟩,
  ⟨105, 96, 4, 8, 40⟩,
  ⟨105, 97, 2, 8, 44⟩,
  ⟨105, 104, 2, 8, 44⟩,
  ⟨105, 105, 0, 10, 40⟩,
  ⟨106, 2, 8, 4, 30⟩,
  ⟨106, 8, 8, 4, 30⟩,
  ⟨106, 10, 6, 6, 44⟩,
  ⟨106, 32, 6, 8, 30⟩,
  ⟨106, 34, 6, 8, 44⟩,
  ⟨106, 40, 6, 8, 44⟩,
  ⟨106, 42, 6, 8, 46⟩,
  ⟨106, 64, 6, 8, 30⟩,
  ⟨106, 66, 6, 8, 44⟩,
  ⟨106, 72, 6, 8, 44⟩,
  ⟨106, 74, 6, 8, 46⟩,
  ⟨106, 96, 4, 8, 40⟩,
  ⟨106, 98, 2, 8, 44⟩,
  ⟨106, 104, 2, 8, 44⟩,
  ⟨106, 106, 0, 10, 40⟩,
  ⟨107, 1, 6, 4, 34⟩,
  ⟨107, 2, 6, 4, 34⟩,
  ⟨107, 8, 6, 2, 32⟩,
  ⟨107, 9, 6, 4, 52⟩,
  ⟨107, 10, 6, 4, 52⟩,
  ⟨107, 32, 6, 6, 34⟩,
  ⟨107, 33, 4, 6, 52⟩,
  ⟨107, 34, 4, 6, 52⟩,
  ⟨107, 40, 4, 6, 52⟩,
  ⟨107, 41, 4, 6, 60⟩,
  ⟨107, 42, 4, 6, 60⟩,
  ⟨107, 64, 6, 6, 34⟩,
  ⟨107, 65, 4, 6, 52⟩,
  ⟨107, 66, 4, 6, 52⟩,
  ⟨107, 72, 4, 6, 52⟩,
  ⟨107, 73, 4, 6, 60⟩,
  ⟨107, 74, 4, 6, 60⟩,
  ⟨107, 96, 4, 8, 46⟩,
  ⟨107, 97, 2, 8, 52⟩,
  ⟨107, 98, 2, 8, 52⟩,
  ⟨107, 104, 2, 8, 54⟩,
  ⟨107, 105, 2, 8, 54⟩,
  ⟨107, 106, 2, 8, 54⟩,
  ⟨108, 4, 6, 6, 28⟩,
  ⟨108, 8, 6, 6, 28⟩,
  ⟨108, 32, 6, 6, 28⟩,
  ⟨108, 36, 6, 8, 42⟩,
  ⟨108, 40, 6, 8, 42⟩,
  ⟨108, 64, 6, 6, 28⟩,
  ⟨108, 68, 6, 8, 42⟩,
  ⟨108, 72, 6, 8, 42⟩,
  ⟨108, 96, 4, 8, 42⟩,
  ⟨108, 100, 4, 8, 46⟩,
  ⟨108, 104, 4, 8, 46⟩]

theorem erdos1011PriceS8L5Range104Keys : erdos1011PriceS8L5Range104Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS8L5Range104Domain 104 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS8L5Range104Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceS8L5Limit erdos1011PriceS8L5Bad erdos1011PriceS8L5Range104Table = true := by
  decide +kernel

theorem erdos1011PriceS8L5Range104 {R J : Nat}
    (hR : 104 ≤ R ∧ R < 109) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L5Limit R ∨ (R,J) ∈ erdos1011PriceS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS8L5Range104Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS8L5Range104Keys erdos1011PriceS8L5Range104Check hR hJdom hsub

#print axioms erdos1011PriceS8L5Range104
