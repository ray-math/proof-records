import ProofLab.Erdos1011PriceS8L5Base

def erdos1011PriceS8L5Range253Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceS8L5Range253Table : List Erdos1011PriceWitness := [
  ⟨253, 1, 3, 1, 25⟩,
  ⟨253, 4, 3, 1, 25⟩,
  ⟨253, 5, 3, 3, 42⟩,
  ⟨253, 8, 3, 3, 26⟩,
  ⟨253, 9, 3, 3, 42⟩,
  ⟨253, 16, 3, 3, 26⟩,
  ⟨253, 20, 3, 3, 42⟩,
  ⟨253, 32, 3, 3, 26⟩,
  ⟨253, 33, 3, 3, 42⟩,
  ⟨253, 36, 3, 3, 42⟩,
  ⟨253, 37, 3, 4, 56⟩,
  ⟨253, 40, 3, 5, 44⟩,
  ⟨253, 41, 2, 6, 56⟩,
  ⟨253, 48, 3, 5, 44⟩,
  ⟨253, 52, 2, 6, 56⟩,
  ⟨253, 64, 3, 3, 26⟩,
  ⟨253, 65, 3, 3, 42⟩,
  ⟨253, 68, 3, 3, 42⟩,
  ⟨253, 69, 3, 4, 56⟩,
  ⟨253, 72, 3, 5, 44⟩,
  ⟨253, 73, 2, 6, 56⟩,
  ⟨253, 80, 3, 5, 44⟩,
  ⟨253, 84, 2, 6, 56⟩,
  ⟨253, 96, 2, 6, 42⟩,
  ⟨253, 97, 2, 6, 52⟩,
  ⟨253, 100, 2, 6, 52⟩,
  ⟨253, 101, 2, 6, 62⟩,
  ⟨253, 104, 2, 6, 52⟩,
  ⟨253, 105, 2, 6, 62⟩,
  ⟨253, 112, 2, 6, 52⟩,
  ⟨253, 116, 2, 6, 62⟩,
  ⟨253, 128, 3, 3, 26⟩,
  ⟨253, 129, 3, 3, 42⟩,
  ⟨253, 132, 3, 3, 42⟩,
  ⟨253, 133, 3, 4, 56⟩,
  ⟨253, 136, 3, 5, 44⟩,
  ⟨253, 137, 2, 6, 56⟩,
  ⟨253, 144, 3, 5, 44⟩,
  ⟨253, 148, 2, 6, 56⟩,
  ⟨253, 160, 2, 6, 42⟩,
  ⟨253, 161, 2, 6, 52⟩,
  ⟨253, 164, 2, 6, 52⟩,
  ⟨253, 165, 2, 6, 62⟩,
  ⟨253, 168, 2, 6, 52⟩,
  ⟨253, 169, 2, 6, 62⟩,
  ⟨253, 176, 2, 6, 52⟩,
  ⟨253, 180, 2, 6, 62⟩,
  ⟨253, 192, 2, 6, 42⟩,
  ⟨253, 193, 2, 6, 52⟩,
  ⟨253, 196, 2, 6, 52⟩,
  ⟨253, 197, 2, 6, 62⟩,
  ⟨253, 200, 2, 6, 52⟩,
  ⟨253, 201, 2, 6, 62⟩,
  ⟨253, 208, 2, 6, 52⟩,
  ⟨253, 212, 2, 6, 62⟩,
  ⟨253, 224, 2, 6, 52⟩,
  ⟨253, 225, 0, 10, 58⟩,
  ⟨253, 228, 0, 10, 58⟩,
  ⟨253, 229, 0, 8, 62⟩,
  ⟨253, 232, 0, 10, 58⟩,
  ⟨253, 233, 0, 8, 62⟩,
  ⟨253, 240, 0, 10, 58⟩,
  ⟨253, 244, 0, 8, 62⟩]

theorem erdos1011PriceS8L5Range253Keys : erdos1011PriceS8L5Range253Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS8L5Range253Domain 253 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS8L5Range253Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceS8L5Limit erdos1011PriceS8L5Bad erdos1011PriceS8L5Range253Table = true := by
  decide +kernel

theorem erdos1011PriceS8L5Range253 {R J : Nat}
    (hR : 253 ≤ R ∧ R < 254) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L5Limit R ∨ (R,J) ∈ erdos1011PriceS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS8L5Range253Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS8L5Range253Keys erdos1011PriceS8L5Range253Check hR hJdom hsub

#print axioms erdos1011PriceS8L5Range253
