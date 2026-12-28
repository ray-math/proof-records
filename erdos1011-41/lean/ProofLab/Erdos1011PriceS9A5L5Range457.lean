import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range457Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range457Table : List Erdos1011PriceWitness := [
  ⟨457, 1, 8, 4, 38⟩,
  ⟨457, 8, 8, 4, 38⟩,
  ⟨457, 9, 6, 6, 60⟩,
  ⟨457, 64, 6, 8, 40⟩,
  ⟨457, 65, 6, 8, 60⟩,
  ⟨457, 72, 6, 8, 60⟩,
  ⟨457, 73, 6, 8, 68⟩,
  ⟨457, 128, 6, 8, 40⟩,
  ⟨457, 129, 6, 8, 60⟩,
  ⟨457, 136, 6, 8, 60⟩,
  ⟨457, 137, 6, 8, 68⟩,
  ⟨457, 192, 6, 8, 60⟩,
  ⟨457, 193, 6, 8, 70⟩,
  ⟨457, 200, 6, 8, 70⟩,
  ⟨457, 201, 6, 10, 68⟩,
  ⟨457, 256, 6, 8, 40⟩,
  ⟨457, 257, 6, 8, 60⟩,
  ⟨457, 264, 6, 8, 60⟩,
  ⟨457, 265, 6, 8, 68⟩,
  ⟨457, 320, 6, 8, 60⟩,
  ⟨457, 321, 6, 8, 70⟩,
  ⟨457, 328, 6, 8, 70⟩,
  ⟨457, 329, 6, 10, 68⟩,
  ⟨457, 384, 6, 8, 60⟩,
  ⟨457, 385, 6, 8, 70⟩,
  ⟨457, 392, 6, 8, 70⟩,
  ⟨457, 393, 6, 10, 68⟩,
  ⟨457, 448, 3, 10, 58⟩,
  ⟨457, 449, 0, 10, 56⟩,
  ⟨457, 456, 0, 10, 56⟩,
  ⟨457, 457, 0, 10, 50⟩,
  ⟨458, 2, 8, 4, 38⟩,
  ⟨458, 8, 8, 4, 38⟩,
  ⟨458, 10, 6, 6, 60⟩,
  ⟨458, 64, 6, 8, 40⟩,
  ⟨458, 66, 6, 8, 60⟩,
  ⟨458, 72, 6, 8, 60⟩,
  ⟨458, 74, 6, 8, 68⟩,
  ⟨458, 128, 6, 8, 40⟩,
  ⟨458, 130, 6, 8, 60⟩,
  ⟨458, 136, 6, 8, 60⟩,
  ⟨458, 138, 6, 8, 68⟩,
  ⟨458, 192, 6, 8, 60⟩,
  ⟨458, 194, 6, 8, 70⟩,
  ⟨458, 200, 6, 8, 70⟩,
  ⟨458, 202, 6, 10, 68⟩,
  ⟨458, 256, 6, 8, 40⟩,
  ⟨458, 258, 6, 8, 60⟩,
  ⟨458, 264, 6, 8, 60⟩,
  ⟨458, 266, 6, 8, 68⟩,
  ⟨458, 320, 6, 8, 60⟩,
  ⟨458, 322, 6, 8, 70⟩,
  ⟨458, 328, 6, 8, 70⟩,
  ⟨458, 330, 6, 10, 68⟩,
  ⟨458, 384, 6, 8, 60⟩,
  ⟨458, 386, 6, 8, 70⟩,
  ⟨458, 392, 6, 8, 70⟩,
  ⟨458, 394, 6, 10, 68⟩,
  ⟨458, 448, 3, 10, 58⟩,
  ⟨458, 450, 0, 10, 56⟩,
  ⟨458, 456, 0, 10, 56⟩,
  ⟨458, 458, 0, 10, 50⟩]

theorem erdos1011PriceS9A5L5Range457Keys : erdos1011PriceS9A5L5Range457Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range457Domain 457 2 := by decide +kernel

theorem erdos1011PriceS9A5L5Range457Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range457Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range457 {R J : Nat}
    (hR : 457 ≤ R ∧ R < 459) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range457Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range457Keys erdos1011PriceS9A5L5Range457Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range457
