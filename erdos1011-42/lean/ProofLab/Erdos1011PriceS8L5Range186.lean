import ProofLab.Erdos1011PriceS8L5Base

def erdos1011PriceS8L5Range186Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceS8L5Range186Table : List Erdos1011PriceWitness := [
  ⟨186, 2, 6, 2, 32⟩,
  ⟨186, 8, 6, 4, 34⟩,
  ⟨186, 10, 6, 4, 52⟩,
  ⟨186, 16, 6, 4, 34⟩,
  ⟨186, 18, 6, 4, 52⟩,
  ⟨186, 32, 6, 6, 34⟩,
  ⟨186, 34, 4, 6, 52⟩,
  ⟨186, 40, 4, 6, 52⟩,
  ⟨186, 42, 4, 6, 60⟩,
  ⟨186, 48, 4, 6, 52⟩,
  ⟨186, 50, 4, 6, 60⟩,
  ⟨186, 128, 6, 6, 34⟩,
  ⟨186, 130, 4, 6, 52⟩,
  ⟨186, 136, 4, 6, 52⟩,
  ⟨186, 138, 4, 6, 60⟩,
  ⟨186, 144, 4, 6, 52⟩,
  ⟨186, 146, 4, 6, 60⟩,
  ⟨186, 160, 4, 8, 46⟩,
  ⟨186, 162, 2, 8, 54⟩,
  ⟨186, 168, 2, 8, 52⟩,
  ⟨186, 170, 2, 8, 54⟩,
  ⟨186, 176, 2, 8, 52⟩,
  ⟨186, 178, 2, 8, 54⟩,
  ⟨187, 1, 4, 4, 32⟩,
  ⟨187, 2, 4, 2, 32⟩,
  ⟨187, 8, 4, 2, 32⟩,
  ⟨187, 9, 4, 4, 50⟩,
  ⟨187, 10, 4, 4, 50⟩,
  ⟨187, 16, 4, 4, 32⟩,
  ⟨187, 18, 4, 4, 50⟩,
  ⟨187, 32, 4, 4, 32⟩,
  ⟨187, 33, 4, 6, 50⟩,
  ⟨187, 34, 4, 4, 50⟩,
  ⟨187, 40, 4, 4, 50⟩,
  ⟨187, 41, 4, 6, 62⟩,
  ⟨187, 42, 4, 6, 62⟩,
  ⟨187, 48, 4, 6, 50⟩,
  ⟨187, 50, 4, 6, 62⟩,
  ⟨187, 128, 4, 4, 32⟩,
  ⟨187, 129, 4, 6, 50⟩,
  ⟨187, 130, 4, 4, 50⟩,
  ⟨187, 136, 4, 4, 50⟩,
  ⟨187, 137, 4, 6, 62⟩,
  ⟨187, 138, 4, 6, 62⟩,
  ⟨187, 144, 4, 6, 50⟩,
  ⟨187, 146, 4, 6, 62⟩,
  ⟨187, 160, 4, 6, 50⟩,
  ⟨187, 161, 2, 8, 60⟩,
  ⟨187, 162, 3, 7, 61⟩,
  ⟨187, 168, 3, 7, 61⟩,
  ⟨187, 169, 2, 8, 64⟩,
  ⟨187, 170, 2, 8, 66⟩,
  ⟨187, 176, 2, 8, 60⟩,
  ⟨187, 178, 2, 8, 64⟩,
  ⟨188, 4, 6, 4, 30⟩,
  ⟨188, 8, 6, 6, 30⟩,
  ⟨188, 16, 6, 4, 30⟩,
  ⟨188, 20, 4, 6, 48⟩,
  ⟨188, 32, 6, 6, 30⟩,
  ⟨188, 36, 4, 6, 48⟩,
  ⟨188, 40, 4, 6, 48⟩,
  ⟨188, 48, 4, 6, 48⟩,
  ⟨188, 52, 4, 6, 56⟩,
  ⟨188, 128, 6, 6, 30⟩,
  ⟨188, 132, 4, 6, 48⟩,
  ⟨188, 136, 4, 6, 48⟩,
  ⟨188, 144, 4, 6, 48⟩,
  ⟨188, 148, 4, 6, 56⟩,
  ⟨188, 160, 4, 6, 48⟩,
  ⟨188, 164, 4, 8, 56⟩,
  ⟨188, 168, 3, 8, 56⟩,
  ⟨188, 176, 4, 8, 56⟩,
  ⟨188, 180, 4, 8, 58⟩]

theorem erdos1011PriceS8L5Range186Keys : erdos1011PriceS8L5Range186Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS8L5Range186Domain 186 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS8L5Range186Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceS8L5Limit erdos1011PriceS8L5Bad erdos1011PriceS8L5Range186Table = true := by
  decide +kernel

theorem erdos1011PriceS8L5Range186 {R J : Nat}
    (hR : 186 ≤ R ∧ R < 189) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L5Limit R ∨ (R,J) ∈ erdos1011PriceS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS8L5Range186Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS8L5Range186Keys erdos1011PriceS8L5Range186Check hR hJdom hsub

#print axioms erdos1011PriceS8L5Range186
