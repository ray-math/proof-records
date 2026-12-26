import ProofLab.Erdos1011PriceS8L5Base

def erdos1011PriceS8L5Range202Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceS8L5Range202Table : List Erdos1011PriceWitness := [
  ⟨202, 2, 8, 4, 30⟩,
  ⟨202, 8, 8, 4, 30⟩,
  ⟨202, 10, 6, 6, 44⟩,
  ⟨202, 64, 6, 8, 30⟩,
  ⟨202, 66, 6, 8, 44⟩,
  ⟨202, 72, 6, 8, 44⟩,
  ⟨202, 74, 6, 8, 46⟩,
  ⟨202, 128, 6, 8, 30⟩,
  ⟨202, 130, 6, 8, 44⟩,
  ⟨202, 136, 6, 8, 44⟩,
  ⟨202, 138, 6, 8, 46⟩,
  ⟨202, 192, 4, 8, 40⟩,
  ⟨202, 194, 2, 8, 44⟩,
  ⟨202, 200, 2, 8, 44⟩,
  ⟨202, 202, 0, 10, 40⟩,
  ⟨203, 1, 6, 4, 34⟩,
  ⟨203, 2, 6, 4, 34⟩,
  ⟨203, 8, 6, 2, 32⟩,
  ⟨203, 9, 6, 4, 52⟩,
  ⟨203, 10, 6, 4, 52⟩,
  ⟨203, 64, 6, 6, 34⟩,
  ⟨203, 65, 4, 6, 52⟩,
  ⟨203, 66, 4, 6, 52⟩,
  ⟨203, 72, 4, 6, 52⟩,
  ⟨203, 73, 4, 6, 60⟩,
  ⟨203, 74, 4, 6, 60⟩,
  ⟨203, 128, 6, 6, 34⟩,
  ⟨203, 129, 4, 6, 52⟩,
  ⟨203, 130, 4, 6, 52⟩,
  ⟨203, 136, 4, 6, 52⟩,
  ⟨203, 137, 4, 6, 60⟩,
  ⟨203, 138, 4, 6, 60⟩,
  ⟨203, 192, 4, 8, 46⟩,
  ⟨203, 193, 2, 8, 52⟩,
  ⟨203, 194, 2, 8, 52⟩,
  ⟨203, 200, 2, 8, 54⟩,
  ⟨203, 201, 2, 8, 54⟩,
  ⟨203, 202, 2, 8, 54⟩,
  ⟨204, 4, 6, 6, 28⟩,
  ⟨204, 8, 6, 6, 28⟩,
  ⟨204, 64, 6, 6, 28⟩,
  ⟨204, 68, 6, 8, 42⟩,
  ⟨204, 72, 6, 8, 42⟩,
  ⟨204, 128, 6, 6, 28⟩,
  ⟨204, 132, 6, 8, 42⟩,
  ⟨204, 136, 6, 8, 42⟩,
  ⟨204, 192, 4, 8, 42⟩,
  ⟨204, 196, 4, 8, 46⟩,
  ⟨204, 200, 4, 8, 46⟩,
  ⟨205, 1, 6, 2, 32⟩,
  ⟨205, 4, 6, 4, 34⟩,
  ⟨205, 5, 6, 4, 52⟩,
  ⟨205, 8, 6, 4, 34⟩,
  ⟨205, 9, 6, 4, 52⟩,
  ⟨205, 64, 6, 6, 34⟩,
  ⟨205, 65, 4, 6, 52⟩,
  ⟨205, 68, 4, 6, 52⟩,
  ⟨205, 69, 4, 6, 60⟩,
  ⟨205, 72, 4, 6, 52⟩,
  ⟨205, 73, 4, 6, 60⟩,
  ⟨205, 128, 6, 6, 34⟩,
  ⟨205, 129, 4, 6, 52⟩,
  ⟨205, 132, 4, 6, 52⟩,
  ⟨205, 133, 4, 6, 60⟩,
  ⟨205, 136, 4, 6, 52⟩,
  ⟨205, 137, 4, 6, 60⟩,
  ⟨205, 192, 4, 8, 46⟩,
  ⟨205, 193, 2, 8, 54⟩,
  ⟨205, 196, 2, 8, 52⟩,
  ⟨205, 197, 2, 8, 54⟩,
  ⟨205, 200, 2, 8, 52⟩,
  ⟨205, 201, 2, 8, 54⟩]

theorem erdos1011PriceS8L5Range202Keys : erdos1011PriceS8L5Range202Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS8L5Range202Domain 202 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS8L5Range202Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceS8L5Limit erdos1011PriceS8L5Bad erdos1011PriceS8L5Range202Table = true := by
  decide +kernel

theorem erdos1011PriceS8L5Range202 {R J : Nat}
    (hR : 202 ≤ R ∧ R < 206) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L5Limit R ∨ (R,J) ∈ erdos1011PriceS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS8L5Range202Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS8L5Range202Keys erdos1011PriceS8L5Range202Check hR hJdom hsub

#print axioms erdos1011PriceS8L5Range202
