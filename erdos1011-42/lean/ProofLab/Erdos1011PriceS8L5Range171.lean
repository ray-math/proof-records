import ProofLab.Erdos1011PriceS8L5Base

def erdos1011PriceS8L5Range171Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceS8L5Range171Table : List Erdos1011PriceWitness := [
  ⟨171, 1, 6, 4, 34⟩,
  ⟨171, 2, 6, 4, 34⟩,
  ⟨171, 8, 6, 2, 32⟩,
  ⟨171, 9, 6, 4, 52⟩,
  ⟨171, 10, 6, 4, 52⟩,
  ⟨171, 32, 6, 6, 34⟩,
  ⟨171, 33, 4, 6, 52⟩,
  ⟨171, 34, 4, 6, 52⟩,
  ⟨171, 40, 4, 6, 52⟩,
  ⟨171, 41, 4, 6, 60⟩,
  ⟨171, 42, 4, 6, 60⟩,
  ⟨171, 128, 6, 6, 34⟩,
  ⟨171, 129, 4, 6, 52⟩,
  ⟨171, 130, 4, 6, 52⟩,
  ⟨171, 136, 4, 6, 52⟩,
  ⟨171, 137, 4, 6, 60⟩,
  ⟨171, 138, 4, 6, 60⟩,
  ⟨171, 160, 4, 8, 46⟩,
  ⟨171, 161, 2, 8, 52⟩,
  ⟨171, 162, 2, 8, 52⟩,
  ⟨171, 168, 2, 8, 54⟩,
  ⟨171, 169, 2, 8, 54⟩,
  ⟨171, 170, 2, 8, 54⟩,
  ⟨172, 4, 6, 6, 28⟩,
  ⟨172, 8, 6, 6, 28⟩,
  ⟨172, 32, 6, 6, 28⟩,
  ⟨172, 36, 6, 8, 42⟩,
  ⟨172, 40, 6, 8, 42⟩,
  ⟨172, 128, 6, 6, 28⟩,
  ⟨172, 132, 6, 8, 42⟩,
  ⟨172, 136, 6, 8, 42⟩,
  ⟨172, 160, 4, 8, 42⟩,
  ⟨172, 164, 4, 8, 46⟩,
  ⟨172, 168, 4, 8, 46⟩,
  ⟨173, 1, 6, 2, 32⟩,
  ⟨173, 4, 6, 4, 34⟩,
  ⟨173, 5, 6, 4, 52⟩,
  ⟨173, 8, 6, 4, 34⟩,
  ⟨173, 9, 6, 4, 52⟩,
  ⟨173, 32, 6, 6, 34⟩,
  ⟨173, 33, 4, 6, 52⟩,
  ⟨173, 36, 4, 6, 52⟩,
  ⟨173, 37, 4, 6, 60⟩,
  ⟨173, 40, 4, 6, 52⟩,
  ⟨173, 41, 4, 6, 60⟩,
  ⟨173, 128, 6, 6, 34⟩,
  ⟨173, 129, 4, 6, 52⟩,
  ⟨173, 132, 4, 6, 52⟩,
  ⟨173, 133, 4, 6, 60⟩,
  ⟨173, 136, 4, 6, 52⟩,
  ⟨173, 137, 4, 6, 60⟩,
  ⟨173, 160, 4, 8, 46⟩,
  ⟨173, 161, 2, 8, 54⟩,
  ⟨173, 164, 2, 8, 52⟩,
  ⟨173, 165, 2, 8, 54⟩,
  ⟨173, 168, 2, 8, 52⟩,
  ⟨173, 169, 2, 8, 54⟩,
  ⟨174, 2, 6, 4, 30⟩,
  ⟨174, 4, 6, 6, 30⟩,
  ⟨174, 8, 6, 4, 30⟩,
  ⟨174, 10, 4, 6, 48⟩,
  ⟨174, 32, 6, 6, 30⟩,
  ⟨174, 34, 4, 6, 48⟩,
  ⟨174, 36, 4, 6, 48⟩,
  ⟨174, 40, 4, 6, 48⟩,
  ⟨174, 42, 4, 6, 56⟩,
  ⟨174, 128, 6, 6, 30⟩,
  ⟨174, 130, 4, 6, 48⟩,
  ⟨174, 132, 4, 6, 48⟩,
  ⟨174, 136, 4, 6, 48⟩,
  ⟨174, 138, 4, 6, 56⟩,
  ⟨174, 160, 4, 6, 48⟩,
  ⟨174, 162, 4, 8, 56⟩,
  ⟨174, 164, 3, 8, 56⟩,
  ⟨174, 168, 4, 8, 56⟩,
  ⟨174, 170, 4, 8, 58⟩]

theorem erdos1011PriceS8L5Range171Keys : erdos1011PriceS8L5Range171Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS8L5Range171Domain 171 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS8L5Range171Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceS8L5Limit erdos1011PriceS8L5Bad erdos1011PriceS8L5Range171Table = true := by
  decide +kernel

theorem erdos1011PriceS8L5Range171 {R J : Nat}
    (hR : 171 ≤ R ∧ R < 175) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L5Limit R ∨ (R,J) ∈ erdos1011PriceS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS8L5Range171Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS8L5Range171Keys erdos1011PriceS8L5Range171Check hR hJdom hsub

#print axioms erdos1011PriceS8L5Range171
