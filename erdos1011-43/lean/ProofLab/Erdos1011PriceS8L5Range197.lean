import ProofLab.Erdos1011PriceS8L5Base

def erdos1011PriceS8L5Range197Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceS8L5Range197Table : List Erdos1011PriceWitness := [
  ⟨197, 1, 8, 4, 30⟩,
  ⟨197, 4, 8, 4, 30⟩,
  ⟨197, 5, 6, 6, 44⟩,
  ⟨197, 64, 6, 8, 30⟩,
  ⟨197, 65, 6, 8, 44⟩,
  ⟨197, 68, 6, 8, 44⟩,
  ⟨197, 69, 6, 8, 46⟩,
  ⟨197, 128, 6, 8, 30⟩,
  ⟨197, 129, 6, 8, 44⟩,
  ⟨197, 132, 6, 8, 44⟩,
  ⟨197, 133, 6, 8, 46⟩,
  ⟨197, 192, 4, 8, 40⟩,
  ⟨197, 193, 2, 8, 44⟩,
  ⟨197, 196, 2, 8, 44⟩,
  ⟨197, 197, 0, 10, 40⟩,
  ⟨198, 2, 6, 6, 28⟩,
  ⟨198, 4, 6, 6, 28⟩,
  ⟨198, 64, 6, 6, 28⟩,
  ⟨198, 66, 6, 8, 42⟩,
  ⟨198, 68, 6, 8, 42⟩,
  ⟨198, 128, 6, 6, 28⟩,
  ⟨198, 130, 6, 8, 42⟩,
  ⟨198, 132, 6, 8, 42⟩,
  ⟨198, 192, 4, 8, 42⟩,
  ⟨198, 194, 4, 8, 46⟩,
  ⟨198, 196, 4, 8, 46⟩,
  ⟨199, 1, 6, 4, 30⟩,
  ⟨199, 2, 6, 6, 30⟩,
  ⟨199, 4, 6, 4, 30⟩,
  ⟨199, 5, 4, 6, 48⟩,
  ⟨199, 64, 6, 6, 30⟩,
  ⟨199, 65, 4, 6, 48⟩,
  ⟨199, 66, 4, 6, 48⟩,
  ⟨199, 68, 4, 6, 48⟩,
  ⟨199, 69, 4, 6, 56⟩,
  ⟨199, 128, 6, 6, 30⟩,
  ⟨199, 129, 4, 6, 48⟩,
  ⟨199, 130, 4, 6, 48⟩,
  ⟨199, 132, 4, 6, 48⟩,
  ⟨199, 133, 4, 6, 56⟩,
  ⟨199, 192, 4, 6, 48⟩,
  ⟨199, 193, 4, 8, 56⟩,
  ⟨199, 194, 3, 8, 56⟩,
  ⟨199, 196, 4, 8, 56⟩,
  ⟨199, 197, 4, 8, 58⟩,
  ⟨200, 8, 8, 6, 22⟩,
  ⟨200, 64, 8, 8, 24⟩,
  ⟨200, 72, 8, 8, 32⟩,
  ⟨200, 128, 8, 8, 24⟩,
  ⟨200, 136, 8, 8, 32⟩,
  ⟨200, 192, 4, 10, 32⟩,
  ⟨200, 200, 0, 10, 30⟩,
  ⟨201, 1, 8, 4, 30⟩,
  ⟨201, 8, 8, 4, 30⟩,
  ⟨201, 9, 6, 6, 44⟩,
  ⟨201, 64, 6, 8, 30⟩,
  ⟨201, 65, 6, 8, 44⟩,
  ⟨201, 72, 6, 8, 44⟩,
  ⟨201, 73, 6, 8, 46⟩,
  ⟨201, 128, 6, 8, 30⟩,
  ⟨201, 129, 6, 8, 44⟩,
  ⟨201, 136, 6, 8, 44⟩,
  ⟨201, 137, 6, 8, 46⟩,
  ⟨201, 192, 4, 8, 40⟩,
  ⟨201, 193, 2, 8, 44⟩,
  ⟨201, 200, 2, 8, 44⟩,
  ⟨201, 201, 0, 10, 40⟩]

theorem erdos1011PriceS8L5Range197Keys : erdos1011PriceS8L5Range197Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS8L5Range197Domain 197 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS8L5Range197Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceS8L5Limit erdos1011PriceS8L5Bad erdos1011PriceS8L5Range197Table = true := by
  decide +kernel

theorem erdos1011PriceS8L5Range197 {R J : Nat}
    (hR : 197 ≤ R ∧ R < 202) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L5Limit R ∨ (R,J) ∈ erdos1011PriceS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS8L5Range197Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS8L5Range197Keys erdos1011PriceS8L5Range197Check hR hJdom hsub

#print axioms erdos1011PriceS8L5Range197
