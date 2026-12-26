import ProofLab.Erdos1011PriceS8L5Base

def erdos1011PriceS8L5Range247Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceS8L5Range247Table : List Erdos1011PriceWitness := [
  ⟨247, 1, 3, 3, 26⟩,
  ⟨247, 2, 3, 3, 26⟩,
  ⟨247, 4, 3, 1, 25⟩,
  ⟨247, 5, 3, 3, 42⟩,
  ⟨247, 16, 3, 1, 25⟩,
  ⟨247, 18, 3, 3, 42⟩,
  ⟨247, 20, 3, 3, 42⟩,
  ⟨247, 32, 3, 3, 26⟩,
  ⟨247, 33, 3, 5, 44⟩,
  ⟨247, 34, 3, 5, 44⟩,
  ⟨247, 36, 3, 3, 42⟩,
  ⟨247, 37, 2, 6, 56⟩,
  ⟨247, 48, 3, 3, 42⟩,
  ⟨247, 50, 2, 6, 56⟩,
  ⟨247, 52, 3, 4, 56⟩,
  ⟨247, 64, 3, 3, 26⟩,
  ⟨247, 65, 3, 5, 44⟩,
  ⟨247, 66, 3, 5, 44⟩,
  ⟨247, 68, 3, 3, 42⟩,
  ⟨247, 69, 2, 6, 56⟩,
  ⟨247, 80, 3, 3, 42⟩,
  ⟨247, 82, 2, 6, 56⟩,
  ⟨247, 84, 3, 4, 56⟩,
  ⟨247, 96, 2, 6, 42⟩,
  ⟨247, 97, 2, 6, 52⟩,
  ⟨247, 98, 2, 6, 52⟩,
  ⟨247, 100, 2, 6, 52⟩,
  ⟨247, 101, 2, 6, 62⟩,
  ⟨247, 112, 2, 6, 52⟩,
  ⟨247, 114, 2, 6, 62⟩,
  ⟨247, 116, 2, 6, 62⟩,
  ⟨247, 128, 3, 3, 26⟩,
  ⟨247, 129, 3, 5, 44⟩,
  ⟨247, 130, 3, 5, 44⟩,
  ⟨247, 132, 3, 3, 42⟩,
  ⟨247, 133, 2, 6, 56⟩,
  ⟨247, 144, 3, 3, 42⟩,
  ⟨247, 146, 2, 6, 56⟩,
  ⟨247, 148, 3, 4, 56⟩,
  ⟨247, 160, 2, 6, 42⟩,
  ⟨247, 161, 2, 6, 52⟩,
  ⟨247, 162, 2, 6, 52⟩,
  ⟨247, 164, 2, 6, 52⟩,
  ⟨247, 165, 2, 6, 62⟩,
  ⟨247, 176, 2, 6, 52⟩,
  ⟨247, 178, 2, 6, 62⟩,
  ⟨247, 180, 2, 6, 62⟩,
  ⟨247, 192, 2, 6, 42⟩,
  ⟨247, 193, 2, 6, 52⟩,
  ⟨247, 194, 2, 6, 52⟩,
  ⟨247, 196, 2, 6, 52⟩,
  ⟨247, 197, 2, 6, 62⟩,
  ⟨247, 208, 2, 6, 52⟩,
  ⟨247, 210, 2, 6, 62⟩,
  ⟨247, 212, 2, 6, 62⟩,
  ⟨247, 224, 2, 6, 52⟩,
  ⟨247, 225, 0, 10, 58⟩,
  ⟨247, 226, 0, 10, 58⟩,
  ⟨247, 228, 0, 10, 58⟩,
  ⟨247, 229, 0, 8, 62⟩,
  ⟨247, 240, 0, 10, 58⟩,
  ⟨247, 242, 0, 8, 62⟩,
  ⟨247, 244, 0, 8, 62⟩]

theorem erdos1011PriceS8L5Range247Keys : erdos1011PriceS8L5Range247Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS8L5Range247Domain 247 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS8L5Range247Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceS8L5Limit erdos1011PriceS8L5Bad erdos1011PriceS8L5Range247Table = true := by
  decide +kernel

theorem erdos1011PriceS8L5Range247 {R J : Nat}
    (hR : 247 ≤ R ∧ R < 248) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L5Limit R ∨ (R,J) ∈ erdos1011PriceS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS8L5Range247Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS8L5Range247Keys erdos1011PriceS8L5Range247Check hR hJdom hsub

#print axioms erdos1011PriceS8L5Range247
